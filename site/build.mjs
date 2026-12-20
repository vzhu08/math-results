import { readFileSync, readdirSync, mkdirSync, writeFileSync, realpathSync } from 'node:fs'
import { resolve, dirname, sep } from 'node:path'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { base, site, root, catalog, snapshot, route } from './catalog.mjs'
import { citations } from './cite.mjs'
import { markdown } from './markdown.mjs'
import { records } from './record.mjs'
import { home } from './listing.mjs'
import { recordPage } from './evidence.mjs'
import { reader, about, documentPage } from './reader.mjs'
import { paperUrl } from './layout.mjs'
import { engraving, mark } from './art.mjs'

const tree = snapshot(), index = catalog(tree)
const ctx = { tree, index, md: markdown(tree), log: records(tree, index), bibs: citations(tree,index) }
const work = resolve(root, 'site'), out = resolve(work, 'dist')
const manifest = new Set(), pages = [], files = {}
function write(url, content) {
  assert(url.startsWith(base) && !url.includes('..') && !url.includes('\\'))
  if (url.endsWith('/')) {
    pages.push(new URL(url, site).href)
    url += 'index.html'
  }
  assert(!manifest.has(url.toLowerCase()), 'Duplicate file ' + url)
  manifest.add(url.toLowerCase())
  const path = resolve(out, url.slice(1))
  mkdirSync(dirname(path), { recursive: true })
  assert(realpathSync(dirname(path)).startsWith(realpathSync(work) + sep + 'dist' + sep))
  writeFileSync(path, content)
  files[url.slice(base.length)] = createHash('sha256').update(content).digest('hex')
}

function asset(target, source = target) {
  write(base + target, readFileSync(resolve(work, source)))
}

asset('style.css')
asset('ui.js')
write(base + 'trefoil.svg', engraving())
write(base + 'mark.svg', mark)
const modules = 'node_modules/'
const katex = modules + 'katex/dist/'
asset('katex/katex.min.css', katex + 'katex.min.css')
asset('katex/LICENSE.txt', modules + 'katex/LICENSE')
for (const font of readdirSync(resolve(work, katex, 'fonts'))) {
  if (/^KaTeX_[\w-]+\.(woff2?|ttf)$/.test(font)) asset('katex/fonts/' + font, katex + 'fonts/' + font)
}
for (const [family, pkg, name, variants] of [
  ['serif', '@fontsource-variable/source-serif-4', 'source-serif-4-latin-standard', ['normal', 'italic']],
  ['sans', '@fontsource-variable/dm-sans', 'dm-sans-latin-standard', ['normal']],
  ['mono', '@fontsource/ibm-plex-mono', 'ibm-plex-mono-latin-500', ['normal']]
]) {
  for (const variant of variants) {
    asset('fonts/' + family + (variant === 'normal' ? '' : '-italic') + '.woff2',
      `${modules}${pkg}/files/${name}-${variant}.woff2`)
  }
  asset('fonts/' + family + '-LICENSE.txt', modules + pkg + '/LICENSE')
}

write(base, home(ctx))
write(base + 'record/', recordPage(ctx))
write(base + 'about/', about(ctx))
write(base + 'record.json', JSON.stringify({ revision: tree.sha, entries: ctx.log.list }, null, 2) + '\n')
for (const [name, content] of ctx.bibs) write(name, content)
for (const paper of index.papers) write(paperUrl(paper), documentPage(ctx, paper))
for (const [file, bytes] of tree.data) {
  if (file.endsWith('.md')) {
    const note = ctx.md.article(file)
    write(route(file), reader(ctx, file, note, index.byTarget.get(file)))
    for (const e of index.companions.filter(c => c.target.startsWith(file + '#'))) {
      write(e.url, reader(ctx, file, note, e))
    }
  } else if (file === 'CITATION.cff' || /\.(pdf|tex)$/.test(file)) {
    write(base + file, bytes)
  }
}
write(base + 'sitemap.xml', `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
${pages.map(url => '<url><loc>' + url + '</loc></url>').join('\n')}
</urlset>\n`)
write(base + '.nojekyll', '')
mkdirSync(resolve(work,'.cache'), { recursive: true })
writeFileSync(resolve(work,'.cache/build.json'), JSON.stringify({ source: tree.sha, files }))
console.log(`${tree.sha}: ${pages.length} pages, ${index.entries.length} results, ${index.papers.length} PDFs, ${ctx.log.list.length} external records, ${manifest.size} files.`)
