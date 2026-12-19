import { test } from 'node:test'
import assert from 'node:assert/strict'
import { snapshot, catalog, base } from '../catalog.mjs'
import { citations } from '../cite.mjs'
import { markdown } from '../markdown.mjs'
import { records } from '../record.mjs'
import { home } from '../listing.mjs'
import { recordPage } from '../evidence.mjs'
import { reader, about, documentPage } from '../reader.mjs'

const tree = snapshot(), index = catalog(tree), md = markdown(tree)
const ctx = { tree, index, md, log: records(tree, index), bibs: citations(tree,index) }

test('directories expose the complete catalog without live data fetching', () => {
  const list = home(ctx)
  assert.equal(list.split('<li class="entry"').length - 1, index.entries.length + index.papers.length)
  for (const e of index.entries) assert(list.includes('href="' + e.url + '"'), e.title)
  assert(about(ctx).includes('CITATION.cff'))
  const log = recordPage(ctx)
  for (const row of ctx.log.list) assert(log.includes(row.source))
  assert(log.includes('CircuitDisk.contract'))
  assert(log.includes('Independent') || log.includes('independent confirmation'))
})

test('pages distinguish a specific claim, the paper and the project', () => {
  const e = index.byTarget.get('results/eulerian-orientations/CONJECTURE-A.md')
  const text = reader(ctx, e.target, md.article(e.target), e)
  assert(text.includes('random-covers-ice'))
  assert(!text.includes('CircuitDisk.contract'))
  assert(text.includes(e.key))
  const paper = documentPage(ctx, e.papers[0])
  assert(paper.includes('citation_pdf_url') && paper.includes(base + e.papers[0].file))
  assert(paper.includes(e.papers[0].key))
})

test('companions within longer notes get their own citation and a way back', () => {
  for (const e of index.companions.filter(e => e.target.includes('#'))) {
    const [file, id] = e.target.split('#')
    const text = reader(ctx, file, md.article(file), e)
    assert(text.includes('id="' + id + '"'))
    assert(text.includes('href="' + index.byTarget.get(e.parent).url + '#' + id + '"'))
    assert(text.includes(e.key))
  }
})
