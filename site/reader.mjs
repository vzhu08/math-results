import assert from 'node:assert/strict'
import { base, repo, route } from './catalog.mjs'
import { escape as esc, plain } from './markdown.mjs'
import { sourceLink } from './cite.mjs'
import { citeBox, icon, link, layout, paperUrl, report } from './layout.mjs'
import { entryRecord } from './evidence.mjs'

const back = (url, title) => `<div class="crumb">${link(url, icon('back') + ' ' + esc(plain(title)))}</div>`
const credit = '<p class="credit">Research directed by <strong>Vincent Zhu</strong> with AI assistance.</p>'
const noteLink = entry => link(entry.url, esc(plain(entry.title)))
const documents = ({ md }, e) => e.papers.length ? `<section class="papers" id="catalog-papers"><h2>Related documents</h2>
  ${e.papers.map(p => `<div class="document">${icon('paper')}<div>
  ${link(paperUrl(p), md.inline(e.source, p.title))}<div class="sources">
  ${link(base + p.file, 'Read PDF ' + icon('external'))}
  ${p.tex ? link(base + p.tex, 'LaTeX') : ''}${link(paperUrl(p) + '#cite', 'Cite document')}</div></div></div>`).join('')}</section>` : ''

function evidence(ctx, e) {
  const { md } = ctx
  const inline = s => md.inline(e.source, s)
  const highlights = e.highlights.map(f => `<div><strong>${md.inline(f.source, f.title)}</strong>
    <p>${md.inline(f.source, f.summary)}</p>${md.inline(f.source, f.evidence)}</div>`).join('')
  return `<aside class="scope" id="catalog-evidence" aria-label="Evidence and prior work">
    ${e.summary ? `<p>${inline(e.summary)}</p>` : ''}
    <dl><dt>Evidence</dt><dd>${inline(e.evidence)}</dd><dt>Prior work</dt><dd>${inline(e.comparison)}</dd></dl>
    ${highlights ? `<details><summary>Featured claims and proof scope</summary>${highlights}</details>` : ''}</aside>`
}

function sidebar(ctx, headings, file, entry, related) {
  const recordCount = entry ? ctx.log.forEntry(entry).length : 0
  const jumps = entry ? [
    ['catalog-evidence', 'Evidence &amp; prior work'], ...entry.papers.length ? [['catalog-papers','Documents']] : [],
    ...related.length ? [['catalog-companions','Companion results']] : [],
    ['external-record', 'External record (' + recordCount + ')'], ['cite','Cite this result']
  ] : []
  return `<aside class="sidebar"><nav aria-label="Page sections">
    ${jumps.length ? `<div class="jumps">${jumps.map(([id, text]) => link('#' + id, text)).join('')}</div>` : ''}
    ${headings.length && headings.length <= 22 ? `<div class="contents"><b>In this note</b>${headings.map(h =>
      link('#' + h.id, esc(h.text))).join('')}</div>` : ''}
    ${link(sourceLink(ctx.tree.sha, entry?.target || file), 'GitHub source ' + icon('external'), 'source')}
    </nav></aside>`
}

function section(ctx, entry, note, fragment) {
  const file = entry.target.split('#')[0]
  const start = note.body.indexOf(` id="${fragment}"`)
  assert(start > 0, 'No section ' + entry.target)
  const tail = note.body.slice(start)
  const level = note.body[start - 1]
  assert.match(level, /^[2-6]$/)
  const end = tail.search(new RegExp('<h[1-' + level + '] '))
  const excerpt = end < 0 ? tail : tail.slice(0,end)
  return {
    heading: `<h1>${ctx.md.inline(file, entry.title)}</h1>`,
    content: `<p>Excerpt from ${link(route(file) + '#' + fragment, esc(plain(note.title)))}. See the full note for notation and assumptions.</p>
      <h${level}${excerpt}`
  }
}

export function reader(ctx, file, note, entry) {
  const { index, tree } = ctx
  const target = entry?.target || file, fragment = target.split('#')[1]
  const parent = entry?.companion ? index.byTarget.get(entry.parent) :
    index.byTarget.get(file.split('/').slice(0,2).join('/') + '/README.md')
  const related = entry && !entry.companion ? index.companions.filter(e => e.parent === target) : []
  const crumb = parent && parent !== entry ? back(parent.url, parent.title) : back(base, 'All results')
  const title = fragment ? entry.title : note.title
  const [heading] = note.body.match(/^<h1\b[^>]*>.*?<\/h1>/s) || []
  assert(heading, file)
  const parts = fragment ? section(ctx, entry, note, fragment) : { heading, content: note.body.slice(heading.length) }
  const lead = entry ? `<div class="topic">${esc(entry.subject)} · ${entry.companion ? 'Companion result' :
    entry.area === 'observations' ? 'Observation' : 'Research project'}</div>` : ''
  const controls = entry ? `<div class="actions jump-mobile">${link('#cite', 'Cite result')}
    ${link('#external-record', 'External record')}${entry.papers.length ? link('#catalog-papers', 'Documents') : ''}</div>` : ''
  const body = `${crumb}<div class="reader ${entry ? '' : 'guide'}">
    <div class="page-body">${lead}${parts.heading}
    ${entry ? credit + controls + evidence(ctx, entry) + documents(ctx, entry) : ''}
    <article class="prose">${parts.content}</article>
    ${related.length ? `<section id="catalog-companions"><h2>Companion results</h2><ul>${related.map(r =>
      `<li>${noteLink(r)}</li>`).join('')}</ul></section>` : ''}
    ${entry ? entryRecord(ctx, entry) + citeBox(ctx, entry) : ''}
    </div>${sidebar(ctx, fragment ? [] : note.headings, file, entry, related)}</div>`
  const description = entry?.summary || `${title}. Mathematical notes, evidence and sources from Vincent Zhu’s research catalog.`
  return layout(tree, { title, url: route(target), description, body, math: true })
}

export function documentPage(ctx, paper) {
  const { tree, md } = ctx
  const e = paper.parent
  const title = paper.title
  const body = `${back(e.url, e.title)}<div class="text-page">
    <div class="topic">${esc(e.subject)} · ${paper.illustrated ? 'Illustrated note' : 'Preprint'}</div>
    <h1>${md.inline(e.source, title)}</h1>${credit}
    <div class="actions">${link(base + paper.file, icon('paper') + ' Read PDF', 'button')}
    ${paper.tex ? `<a class="button outline" download href="${base + paper.tex}">${icon('download')} LaTeX</a>` : ''}
    ${link(e.url, 'Project &amp; evidence ' + icon('arrow'))}</div>
    <h2>Project summary</h2><p>${md.inline(e.source, e.summary)}</p>
    <p>See ${noteLink(e)} for the argument, verification scope, credits and related results.</p>
    ${citeBox(ctx, paper)}</div>`
  return layout(tree, { title, url: paperUrl(paper), description: title + ' by Vincent Zhu. PDF, citation and verification scope.', body, paper, math: true })
}

export function about(ctx) {
  const { tree } = ctx
  const body = `<div class="text-page about"><h1>About the <em>catalog</em></h1>
    <p class="lead">Vincent Zhu directs this research. AI systems do much of the mathematical exploration,
    proof development, programming and writing. Each note describes the contributions and the limits of its evidence.</p>
    <h2>Reading a result</h2><p>Start with a ${link(base,'project')} for the question and main argument.
    Companion results cover narrower claims and extensions. The catalog also includes
    ${link(base + 'observations/', 'observations')} and ${link(base + 'conjectures/', 'open questions from the literature')}.</p>
    <p>The <strong>Lean included</strong> label means the entry identifies formal work. That may cover a lemma, a conditional implication or an entire theorem.
    Read the claim and hypotheses in the ${link(base + 'verify/', 'verification guide')}. A finite computation covers the cases stated.</p>
    <p>${link(base + 'prior-work/', 'Dated comparisons')} explain which claims we believe are new.
    “Screened” means we reserve judgment. Publication here establishes a public record. It does not establish priority, correctness or peer review.</p>
    <h2>Citing a result</h2><p>Use the BibTeX on a result page to cite that note, or the citation on a document page to cite the PDF.
    Each link identifies a Git revision. The snapshot date tells you which catalog version was cited.
    For the original paper dates and revisions see the ${link(base + 'versions/', 'version history')} and
    ${link(repo + '/releases', 'GitHub releases')}.</p>
    <div class="actions">${link(base + 'citations.bib', icon('download') + ' All BibTeX', 'button outline')}
    ${link(base + 'CITATION.cff', 'Collection citation', 'button outline')}</div>
    <h2>Review and corrections</h2><p>The ${link(base + 'record/', 'external record')} links public citations, subsequent use, confirmations and machine checks to the exact claims involved.
    To report a correction or suggest an addition, include a public source, date, version and precise scope.
    GitHub issues are public. Please keep private material out of reports.</p>
    ${report(tree, null, 'Report evidence or a correction')}</div>`
  return layout(tree, { title:'About the catalog', section:'About', url:base + 'about/',
    description:'How to read, verify, cite and correct the mathematical work directed by Vincent Zhu.', body })
}
