import { execFileSync } from 'node:child_process'
import { posix as path } from 'node:path'
import { fileURLToPath } from 'node:url'
import { strict as assert } from 'node:assert'

export const repo = 'https://github.com/vzhu08/math-results'
export const site = 'https://vzhu08.github.io/math-results/'
export const base = new URL(site).pathname
export const root = fileURLToPath(new URL('../', import.meta.url))
const git = (...args) => execFileSync('git', args, { cwd: root, maxBuffer: 128 * 1024 ** 2 })
const publishable = /^(?:(?:results|observations|conjectures)\/.*\.(?:md|pdf|tex)|(?:COMPANIONS|PRIOR-WORK|README|VERIFY|VERSIONS)\.md|CITATION\.cff|site\/(?:records|receipts)\.json)$/

// Take public content from one Git tree. Never walk a working directory for files to publish.
export function snapshot() {
  const [sha, date] = git('log', '-1', '--format=%H %cs').toString().trim().split(' ')
  const files = new Set(), data = new Map(), inputs = []
  for (const row of git('ls-tree', '-rz', sha).toString().split('\0').filter(Boolean)) {
    const [meta, name] = row.split('\t')
    files.add(name)
    if (!publishable.test(name)) continue
    assert.match(meta, /^100[67]\d\d blob /)
    inputs.push([name, meta.split(' ')[2]])
  }
  const bytes = execFileSync('git', ['cat-file', '--batch'], {
    cwd: root, maxBuffer: 256 * 1024 ** 2, input: inputs.map(([, id]) => id + '\n').join('')
  })
  let i = 0
  for (const [name, id] of inputs) {
    const start = bytes.indexOf(10, i) + 1
    const [hash, type, size] = bytes.toString('utf8', i, start - 1).split(' ')
    assert.equal(hash, id)
    assert.equal(type, 'blob')
    i = start + Number(size) + 1
    data.set(name, bytes.subarray(start, i - 1))
  }
  assert.equal(i, bytes.length)
  function read(name) {
    assert(data.has(name), `Missing published file ${name}`)
    return data.get(name).toString('utf8').replaceAll('\r\n', '\n')
  }
  return { sha, date, files, data, read }
}

export function route(target) {
  const [file, fragment] = target.split('#')
  assert.match(file, /^[\w./-]+\.md$/)
  assert(!file.includes('..'))
  const note = file === 'README.md' ? 'featured' : file.replace(/(?:^|\/)README\.md$/, '').replace(/\.md$/, '')
  return base + note.toLowerCase() + '/' + (fragment ? 'sections/' + fragment + '/' : '')
}

export function resolve(source, href) {
  const [file, fragment] = href.split('#')
  return (file ? path.join(path.dirname(source), file) : source) + (fragment ? '#' + fragment : '')
}

function rows(read, source, width) {
  let heading
  const result = []
  for (const line of read(source).split('\n')) {
    if (line.startsWith('## ')) heading = line.slice(3)
    if (!line.startsWith('| [')) continue
    const cells = line.slice(1, -1).split('|').map(c => c.trim())
    assert.equal(cells.length, width, line)
    const [, title, href] = cells[0].match(/^\[(.+?)\]\(([^)]+)\)/)
    const target = resolve(source, href)
    const [area, project] = target.split('/')
    assert.match(target, /^(results|observations|conjectures)\/[\w-]+\/.+\.md(?:#[\w-]+)?$/)
    result.push({ source, title, target, area, project, heading, cells,
      summary: width === 4 ? cells[1] : '', evidence: cells.at(-2), comparison: cells.at(-1) })
  }
  return result
}

// The December batch in the source index spans several subjects.
const subjects = {
  'young-runs': 'Algebraic combinatorics', 'solid-tableaux': 'Algebraic combinatorics',
  'absolute-gap': 'Algebraic combinatorics', 'ternary-periods': 'Automata and sequences',
  'kimberling-23': 'Automata and sequences', 'kimberling-coverage': 'Automata and sequences',
  'kimberling-12': 'Arithmetic and Diophantine approximation', 'cube-diagonals': 'Arithmetic and Diophantine approximation',
  'sum-product-cycles': 'Arithmetic and Diophantine approximation', 'sun-series': 'Analysis and quadrature',
  'collatz-game': 'Combinatorial games', 'random-collatz': 'Probability',
  'paired-columns': 'Algebraic combinatorics', 'superperm7': 'Automata and sequences',
  'hankel-shifts': 'Automata and sequences', 'kimberling-walk': 'Automata and sequences'
}

export function catalog({ read, data }) {
  const featured = rows(read, 'README.md', 4)
  const projects = ['results', 'observations', 'conjectures'].flatMap(dir => rows(read, dir + '/README.md', 4))
  const companions = rows(read, 'COMPANIONS.md', 3)
  const entries = [...projects, ...companions]
  const byTarget = new Map(entries.map(e => [e.target, e]))
  assert.equal(byTarget.size, entries.length)
  assert.equal(new Set(entries.map(e => route(e.target))).size, entries.length)
  for (const e of entries) {
    const [file] = e.target.split('#')
    assert(data.has(file), file)
    const parent = byTarget.get(`${e.area}/${e.project}/README.md`)
    assert(parent, e.target)
    e.parent = parent.target
    e.companion = e !== parent
    e.subject = subjects[e.project] || parent.heading
    e.url = route(e.target)
    e.key = 'zhu-' + e.url.slice(base.length, -1).replaceAll('/', '-')
    e.highlights = featured.filter(f => f.target === e.target)
    e.lean = /\blean\b/i.test(e.evidence.replace(/\bno lean\b/gi, ''))
    e.papers = []
  }
  for (const f of featured) assert(byTarget.has(f.target), f.target)
  const papers = []
  for (const file of data.keys()) {
    if (!file.endsWith('.pdf')) continue
    const parent = byTarget.get(path.dirname(file) + '/README.md')
    assert(parent, file)
    const tex = file.slice(0, -4) + '.tex'
    const text = data.has(tex) ? read(tex) : ''
    const illustrated = file === 'results/subtree-polynomials/inflections.pdf'
    const title = illustrated ? read('results/subtree-polynomials/INFLECTIONS.md').split('\n')[0].slice(2) :
      (text.match(/pdftitle\s*=\s*\{([^{}]+)\}/) ||
        text.replace(/\\H\{o\}/g, 'ő').match(/\\title(?:\[[^\]]+\])?\s*\{([^{}]+)\}/))?.[1]
    assert(title && (illustrated || /(?:\\author|pdfauthor=)\{Vincent Zhu\}/.test(text)), `Review byline and title in ${file}`)
    const paper = { file, tex: text ? tex : null, illustrated, key: 'zhu-' + file.slice(0, -4).replaceAll('/', '-') + '-pdf',
      title: title.replaceAll('\\\\', ' ').replace(/\s+/g, ' ').replaceAll('--', '–'), parent }
    papers.push(paper)
    parent.papers.push(paper)
    for (const e of companions.filter(c => c.parent === parent.target)) {
      if (e.cells.some(cell => cell.includes('(' + file + ')')) ||
          (illustrated && e.target.endsWith('/INFLECTIONS.md'))) e.papers.push(paper)
    }
  }
  return { projects, companions, entries, byTarget, papers, featured }
}
