import { strict as assert } from 'node:assert'
import { createHash } from 'node:crypto'
import { readdirSync, readFileSync, lstatSync } from 'node:fs'
import { join } from 'node:path'
import { parse } from 'parse5'
import { base, root, site, snapshot, catalog } from './catalog.mjs'
import { citations } from './cite.mjs'
import { records } from './record.mjs'

const tree = snapshot(), index = catalog(tree)
const out = join(root, 'site/dist', base)
const manifest = JSON.parse(readFileSync(join(root, 'site/.cache/build.json'), 'utf8'))
assert.equal(manifest.source, tree.sha, 'Run npm run build for this revision')
const files = new Set(), html = new Map(), links = [], errors = new Set(), pages = []
function inspect(name, node, info) {
  const attrs = Object.fromEntries((node.attrs || []).map(a => [a.name, a.value]))
  if (attrs.id !== undefined) {
    if (!attrs.id || info.ids.has(attrs.id)) errors.add(name + ' duplicate/empty ID #' + attrs.id)
    info.ids.add(attrs.id)
  }
  if (node.tagName === 'h1') info.headings++
  if (node.tagName === 'link' && attrs.rel === 'canonical') info.canonical = attrs.href
  if (node.tagName === 'script' && (attrs.src !== base + 'ui.js' || node.childNodes.length)) errors.add(name + ' unexpected script')
  if (node.tagName === 'img' && attrs.alt === undefined) errors.add(name + ' missing alt text')
  if (attrs.class === 'katex-error') errors.add(name + ' math error')
  if (Object.keys(attrs).some(k => k.startsWith('on'))) errors.add(name + ' inline event handler')
  for (const k of ['href', 'src']) {
    if (k in attrs) links.push({ name, value: attrs[k], asset: k === 'src' })
  }
  for (const child of node.childNodes || []) inspect(name, child, info)
}

for (const file of readdirSync(out, { recursive: true })) {
  const stat = lstatSync(join(out, file))
  if (stat.isDirectory()) continue
  assert(stat.isFile() && !stat.isSymbolicLink(), file)
  const name = file.replaceAll('\\', '/')
  assert.match(name, /^(?:\.nojekyll|[\w./-]+\.(?:html|svg|css|js|woff2?|ttf|txt|bib|cff|pdf|tex|xml|json))$/)
  files.add(name)
  const data = readFileSync(join(out,file))
  assert.equal(createHash('sha256').update(data).digest('hex'), manifest.files[name], 'Unexpected or modified output ' + name)
  if (name.endsWith('.html')) {
    const source = data.toString()
    assert(!/file:\/\/|[A-Za-z]:[\\/]Users[\\/]|\.harness\/|node_modules\/|github_pat_|gh[pousr]_[a-zA-Z0-9]{30}/i.test(source), name)
    const info = { ids: new Set(), headings: 0 }
    const doc = parse(source, { onParseError: e => errors.add(name + ' ' + e.code) })
    inspect(name, doc, info)
    html.set(name, info.ids)
    if (info.headings !== 1) errors.add(name + ' heading count ' + info.headings)
    const url = new URL(name.replace(/index\.html$/, ''), site).href
    if (info.canonical !== url) errors.add(name + ' incorrect canonical')
    pages.push(url)
  } else if (name.endsWith('.css')) {
    for (const m of data.toString().matchAll(/url\(['"]?([^)'"]+)['"]?\)/g)) {
      links.push({ name, value:m[1], asset:true })
    }
  }
}
assert.deepEqual(files, new Set(Object.keys(manifest.files)))
let local = 0
for (const { name, value, asset } of links) {
  const url = new URL(value, new URL(name, site))
  if (url.origin !== new URL(site).origin) {
    if (asset || !['https:', 'http:', 'mailto:'].includes(url.protocol)) errors.add(name + ' external asset or invalid URL ' + value)
    continue
  }
  local++
  const path = decodeURI(url.pathname)
  const file = path.slice(base.length) + (path.endsWith('/') ? 'index.html' : '')
  if (!path.startsWith(base) || !files.has(file)) errors.add(name + ' missing file ' + value)
  else if (url.hash && html.has(file) && !html.get(file).has(decodeURIComponent(url.hash.slice(1)))) {
    errors.add(name + ' missing anchor ' + value)
  }
}
const sitemap = readFileSync(join(out,'sitemap.xml'), 'utf8')
assert.deepEqual(new Set([...sitemap.matchAll(/<loc>(.*?)<\/loc>/g)].map(m => m[1])), new Set(pages))
for (const [name, bytes] of tree.data) {
  if (/\.(pdf|tex|cff)$/.test(name)) assert(bytes.equals(readFileSync(join(out,name))), name)
}
for (const [url, bib] of citations(tree,index)) assert.equal(readFileSync(join(out,url.slice(base.length)), 'utf8'), bib, url)
assert.deepEqual(JSON.parse(readFileSync(join(out,'record.json'))).entries, records(tree,index).list)
if (errors.size) {
  console.error([...errors].slice(0, 35).join('\n'))
  throw new Error(errors.size + ' site errors')
}
console.log(`Checked ${pages.length} pages, ${local} local links and resources, ${files.size} file digests, all citations and external records.`)
