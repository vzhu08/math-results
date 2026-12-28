import { test } from 'node:test'
import assert from 'node:assert/strict'
import { parse } from 'yaml'
import { base, catalog, repo, route, site, snapshot } from '../catalog.mjs'
import { bibPath, citations } from '../cite.mjs'

const tree = snapshot(), index = catalog(tree)

test('GitHub citation identifies this collection', () => {
  const cff = parse(tree.read('CITATION.cff'))
  assert.equal(cff['cff-version'], '1.2.0')
  assert.equal(cff['repository-code'], repo)
  assert.equal(cff.url, site)
  assert.deepEqual(cff.authors, [{ 'family-names': 'Zhu', 'given-names': 'Vincent' }])
})

test('separate project, companion, illustrated note and paper identities', () => {
  const { byTarget, entries, papers, featured } = index
  const root = byTarget.get('results/eulerian-orientations/README.md')
  const extension = byTarget.get('results/eulerian-orientations/CONJECTURE-A.md')
  assert.equal(extension.parent, root.target)
  assert.equal(extension.papers[0], root.papers[0])
  assert.equal(extension.highlights.length, 1)
  assert.equal(byTarget.get('results/young-runs/README.md').highlights.length, 2)
  assert.equal(byTarget.get('results/square13/README.md').papers.length, 2)
  assert.equal(papers.find(p => p.illustrated).tex, null)
  assert(entries.length >= 195 && papers.length >= 37 && featured.length >= 24)
  for (const entry of entries) {
    assert.equal(entry.url, route(entry.target))
    assert(entry.subject && !entry.subject.includes('December'))
  }
  assert.throws(() => route('../outside.md'))
})

test('every note, section and PDF gets one unique, versioned citation', () => {
  const files = citations(tree, index)
  for (const item of [...index.entries, ...index.papers]) {
    const text = files.get(bibPath(item))
    assert.match(text, /^@misc\{zhu-[\w-]+,/)
    assert(text.includes(`/blob/${tree.sha}/${item.target || item.file}}`))
    assert.equal(files.get(base + 'citations.bib').split(text).length, 2)
  }
  assert.match(files.get(base + 'citations.bib'), /90\/\\pi\$/)
})

test('reads accented and wrapped manuscript titles without using the short title', () => {
  const papers = new Map(index.papers.map(paper => [paper.file, paper.title]))
  assert.match(papers.get('results/erdos-889/paper.pdf'), /Erdős and Selfridge/)
  assert.equal(papers.get('results/two-tap-grid/paper.pdf'), 'Small correction terms for two-tap filters over a radix ring')
})
