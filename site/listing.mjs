import { base } from './catalog.mjs'
import { plain, escape as esc } from './markdown.mjs'
import { layout, icon, link, tabs, select, searchBox, noMatches, countText, paperUrl } from './layout.mjs'

function row({ tree, index, log }, item, parent, isPaper = false) {
  const e = isPaper ? item.parent : item
  const related = log.forEntry(e)
  const type = isPaper ? 'paper' : e.companion ? 'companion' : e.area === 'observations' ? 'observation' : 'project'
  const title = plain(item.title)
  const feature = e.highlights.length > 0
  const subject = e.subject
  const summary = isPaper ? plain(e.title) : plain(e.summary || e.highlights[0]?.summary || 'Companion to ' + parent.title)
  const url = isPaper ? paperUrl(item) : e.url
  const keywords = ['Vincent Zhu', e.project, parent.title, e.comparison, e.evidence, e.summary,
    ...e.highlights.map(f => f.title + ' ' + f.summary), ...e.papers.map(p => p.title),
    ...related.map(r => r.title + ' ' + r.by + ' ' + (r.theorems || []).join(' '))]
  const heading = tree.read(e.target.split('#')[0]).split('\n')[0].slice(2)
  const checks = [e.lean && 'lean', related.length && 'record', e.papers.length && 'pdf',
    /checks?|computation|tests?|search/i.test(e.evidence) && 'checks'].filter(Boolean).join(' ')
  const files = isPaper ? [item] : e.papers
  return `<li class="entry" data-item data-kind="${type}" data-subject="${esc(subject)}"
    data-keywords="${esc(plain([heading, ...keywords].join(' ')))}" data-evidence="${checks}" data-feature="${feature}"${isPaper ? ' hidden' : ''}>
    <div class="entry-copy">
    <div class="entry-label">${esc(subject)}${e.companion && !isPaper ? '<span>Companion</span>' : ''}
    ${type === 'observation' ? '<span>Observation</span>' : ''}</div>
    <h2>${link(url, esc(title))}</h2>
    <p>${esc(summary)}</p></div>
    <div class="evidence">${e.lean && !isPaper ? link(url + '#catalog-evidence', icon('check') + ' Lean included', 'lean') : ''}
    ${files.length === 1 ? link(base + files[0].file, icon('paper') + ' PDF', 'file') : files.length > 1 ?
      link(e.url + '#catalog-papers', icon('paper') + ' PDFs', 'file') : ''}
    ${related.length && !isPaper ? link(url + '#external-record', related.length + (related.length === 1 ? ' record' : ' records'), 'record-count') : ''}</div>
    <span class="enter">${icon('arrow')}</span></li>`
}

export function home(ctx) {
  const { tree, index } = ctx
  const { entries, projects, companions, papers, byTarget, featured } = index
  const subjects = [...new Set(projects.map(e => e.subject))].sort()
  const featuredItems = [...new Set(featured.map(f => byTarget.get(f.target)))]
  const all = [...new Set([...featuredItems, ...entries])]
  const menu = [
    ['all', 'All results', entries.length], ['featured', 'Featured', featuredItems.length],
    ['papers', 'Documents', papers.length], ['companions', 'Companions', companions.length],
    ['observations', 'Observations', projects.filter(e => e.area === 'observations').length]
  ]
  const description = 'Research notes, proofs and preprints by Vincent Zhu, with AI assistance. Search the mathematics, check the evidence and cite a specific version.'
  const body = `<section class="intro">
    <div><h1>Mathematical <em>results</em></h1>
    <p>Research notes, proofs and preprints directed by Vincent Zhu<br class="wide"> with AI assistance.</p>
    <div class="figures"><span><b>${projects.length}</b> projects</span><span><b>${companions.length}</b> companion results</span>
    <span>${link(base + '?view=papers', '<b>' + papers.length + '</b> PDFs')}</span></div></div>
    <img class="knot" src="${base}trefoil.svg" width="480" height="318" alt="A wireframe trefoil knot"></section>
    <form class="directory" id="catalog" data-directory>
    <div class="enhance" hidden>
    <div class="filters">${searchBox('Search results or keywords')}
    ${select('subject', 'All subjects', subjects.map(s => [s,s]))}
    ${select('evidence', 'All evidence', [['lean','Lean included'],['checks','Checks or tests'],['pdf','PDF available'],['record','External record']])}</div>
    <div class="tabstrip">${tabs(menu)}${countText}</div></div>
    <noscript><p>Browse all results below or open the ${link(base + 'versions/', 'version history')} for papers.</p></noscript>
    <ul class="entries">${all.map(e => row(ctx, e, byTarget.get(e.parent))).join('')}
    ${papers.map(p => row(ctx, p, p.parent, true)).join('')}</ul>${noMatches}
    <div class="more" hidden><button class="button outline" type="button" data-more>More results ${icon('down')}</button></div>
    </form>
    <aside class="resources">${link(base + 'conjectures/', 'Conjectures &amp; open questions ' + icon('arrow'))}
      ${link(base + 'featured/', 'Featured claims ' + icon('arrow'))}
      ${link(base + 'observations/', 'All observations ' + icon('arrow'))}
      ${link(base + 'record/', 'External checks and use ' + icon('arrow'))}</aside>`
  return layout(tree, { title:'Mathematical results', url:base, description, body })
}
