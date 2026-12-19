import { base, site, repo } from './catalog.mjs'
import { escape as esc, plain } from './markdown.mjs'
import { bibPath, sourceLink } from './cite.mjs'
import { reportLink } from './record.mjs'

const icons = {
  external: 'M5 19 19 5M6 5h13v13', arrow: 'M3 12h17m-7-7 7 7-7 7',
  search: 'M20.5 20.5 16 16M18 10.5a7.5 7.5 0 1 0-15 0 7.5 7.5 0 0 0 15 0',
  close: 'M6 6l12 12M6 18 18 6', down: 'M6 9l6 6 6-6',
  paper: 'M5 3h10l4 4v14H5ZM14 3v6h5M9 13h6M9 17h5',
  copy: 'M8 8h12v13H8ZM15 4V3H3v13h1',
  download: 'M12 3v12M7 10l5 5 5-5M4 16v5h16v-5',
  plus: 'M4 12h16M12 4v16', back: 'M21 12H4m7-7-7 7 7 7',
  check: 'M9 12l2 2 5-5M21 12a9 9 0 1 1-18 0 9 9 0 0 1 18 0',
  sliders: 'M4 7h4m4 0h8M4 17h8m4 0h4M8 5h4v4H8zm4 10h4v4h-4z'
}

export const icon = name => `<svg class="icon" viewBox="0 0 24 24" fill="none" stroke="currentColor"
 stroke-linecap="round" stroke-linejoin="round" stroke-width="1.7" aria-hidden="true"><path d="${icons[name]}"/></svg>`
export const paperUrl = p => base + 'papers/' + p.file.slice('results/'.length, -4) + '/'
export const link = (url, text, cls = '') => `<a href="${esc(url)}"${cls ? ` class="${cls}"` : ''}>${text}</a>`
export const dateLabel = date => new Date(date).toLocaleDateString('en-GB', { day:'numeric', month:'short', year:'numeric', timeZone:'UTC' })
export const report = (tree, entry, label = 'Report evidence') =>
  link(reportLink(tree.sha, entry), label + ' ' + icon('external'), 'button outline')
const absolute = url => new URL(url, site).href

export function layout(tree, { title, url, description, section = 'Catalog', body, paper, math = false }) {
  const nav = [['', 'Catalog'], ['record/', 'External record'], ['about/', 'About']]
  const name = esc(plain(title)) + ' · Vincent Zhu'
  const desc = esc(plain(description))
  return `<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${name}</title>
<meta name="description" content="${desc}">
<meta name="author" content="Vincent Zhu">
<link rel="canonical" href="${absolute(url)}">
<meta property="og:title" content="${name}">
<meta property="og:description" content="${desc}">
<meta property="og:url" content="${absolute(url)}">
<meta property="og:type" content="${paper ? 'article' : 'website'}">
${paper ? `<meta name="citation_title" content="${esc(plain(paper.title))}">
<meta name="citation_author" content="Zhu, Vincent">
<meta name="citation_pdf_url" content="${absolute(base + paper.file)}">` : ''}
<link rel="icon" href="${base}mark.svg" type="image/svg+xml">
<link rel="preload" href="${base}fonts/serif.woff2" as="font" type="font/woff2" crossorigin>
${math ? `<link rel="stylesheet" href="${base}katex/katex.min.css">` : ''}
<link rel="stylesheet" href="${base}style.css">
<script type="module" src="${base}ui.js"></script>
</head><body>
<a class="skip" href="#content">Skip to content</a>
<header class="site-head"><div class="wrap bar">
<a class="brand" href="${base}"><img src="${base}mark.svg" width="37" height="37" alt="">Vincent Zhu</a>
<nav aria-label="Main">${nav.map(([path, label]) =>
    `<a href="${base + path}"${section === label ? ' aria-current="page"' : ''}>${label}</a>`).join('')}
<a class="github" href="${repo}">GitHub ${icon('external')}</a></nav></div></header>
<main id="content" class="wrap">${body}</main>
<footer class="wrap"><div class="foot">
<div><strong>Vincent Zhu</strong><span>Research direction · AI-assisted mathematics</span></div>
<div>${link(base + 'verify/', 'Verification')} ${link(base + 'prior-work/', 'Prior work')} ${link(base + 'versions/', 'Versions')}
${link(base + 'citations.bib', 'All BibTeX ' + icon('download'))}</div></div>
<div class="revision">Catalog snapshot · ${dateLabel(tree.date)} · ${link(repo + '/commit/' + tree.sha, tree.sha.slice(0, 10))}</div>
</footer></body></html>`
}

export function citeBox({ tree, bibs }, item) {
  const path = bibPath(item)
  return `<section class="cite" id="cite"><div class="cite-head"><h2>Cite this ${item.file ? 'document' : 'result'}</h2>
  <div class="actions"><button type="button" class="button outline" data-copy hidden>${icon('copy')} <span aria-live="polite">Copy BibTeX</span></button>
  <a class="button outline" href="${path}" download>${icon('download')} .bib</a></div></div>
  <pre><code>${esc(bibs.get(path).trim())}</code></pre>
  <p class="dim">This citation points to ${link(sourceLink(tree.sha, item.target || item.file), 'revision ' + tree.sha.slice(0, 10))}.
  See ${link(base + 'versions/', 'version history')} for earlier releases.</p></section>`
}

export function searchBox(label) {
  return `<label class="search">${icon('search')}<input type="search" autocomplete="off" aria-label="${label}" placeholder="${label}" name="q">
  <kbd>/</kbd><button type="button" aria-label="Clear search" hidden data-clear>${icon('close')}</button></label>`
}

export function tabs(items) {
  return `<div class="views" role="group" aria-label="View">${items.map(([value, label, count], i) =>
    `<button type="button" data-view="${value}" aria-pressed="${!i}">${label} <span>${count}</span></button>`
  ).join('')}</div>`
}

export function select(name, label, options) {
  return `<label class="select"><select name="${name}" aria-label="${label}">
  <option value="">${label}</option>${options.map(([key, value]) =>
    `<option value="${esc(key)}">${esc(value)}</option>`).join('')}</select>${icon('down')}</label>`
}
export const noMatches = `<p class="empty" hidden>No matching entries. <button type="reset">Clear search and filters</button></p>`
export const countText = '<span class="count" role="status" aria-live="polite"></span>'
