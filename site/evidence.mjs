import { base } from './catalog.mjs'
import { escape as esc, plain } from './markdown.mjs'
import { sourceLink } from './cite.mjs'
import { kinds } from './record.mjs'
import { dateLabel, icon, link, layout, report, tabs, searchBox, noMatches, countText } from './layout.mjs'

function record(ctx, r, inline = false) {
  const { index } = ctx
  const targets = r.targets.map(path => index.byTarget.get(path))
  const tag = inline ? 'h3' : 'h2'
  const replay = r.type === 'replay'
  const journal = r.type === 'journal-review'
  const checked = r.subdir || r.material
  const pinned = path => sourceLink(r.commit, path, r.subdir ? 'tree' : 'blob')
  const source = link(r.source, (replay ? 'Receipt ' + r.id : journal ? 'Journal version' : 'Source passage') + ' ' + icon('external'))
  const label = kinds[r.type]
  const keywords = targets.flatMap(e => [e.project, e.subject, index.byTarget.get(e.parent).title]).join(' ')
  return `<article class="event ${r.type}" id="event-${r.id}" data-kind="${r.type}" data-item data-keywords="${esc(keywords + ' ' + r.commit)}">
    <div class="event-type"><span>${label}</span> <time datetime="${r.date}">${dateLabel(r.date)}</time></div>
    <div><${tag}>${link(r.source, esc(r.title))}</${tag}>
    <div class="by">${esc(r.by)}</div><p>${esc(r.description)}</p>
    ${replay ? `<details><summary>${r.theorems.length === 1 ? 'Checked declaration' : 'Checked declarations (' + r.theorems.length + ')'}</summary>
      <ul>${r.theorems.map(name => `<li><code>${esc(name)}</code></li>`).join('')}</ul></details>` : ''}
    <div class="relates">${targets.map(e => link(e.url, esc(plain(e.title)))).join(' · ')}</div>
    <div class="sources">${source}
    ${r.reference ? link(r.reference, 'Reference ' + icon('external')) : ''}
    ${checked ? link(pinned(checked), (replay ? 'Checked revision ' : journal ? 'Reviewed manuscript ' : 'Cited version ') + r.commit.slice(0, 7))
      : r.targets.map((path, i) => link(pinned(path), 'Cited note ' + (i+1))).join(' ')}
    ${link(base + 'record/#event-' + r.id, 'Permalink')}</div></div></article>`
}

export function entryRecord(ctx, entry) {
  const data = ctx.log.forEntry(entry)
  return `<section id="external-record" class="external">
    <h2>External checks and use</h2>
    ${data.length ? data.map(r => record(ctx, r, true)).join('') :
      '<p>No public evidence has been logged for this result yet. Coverage is incomplete.</p>'}
    <div class="actions">${report(ctx.tree, entry)} ${link(base + 'record/', 'View full record ' + icon('arrow'))}</div>
    </section>`
}

export function recordPage(ctx) {
  const { log, tree } = ctx
  const description = 'Public sources showing where a result was cited, applied, independently confirmed, corrected, reviewed by Is It Solved or checked by an external Lean service.'
  const menu = [['all','All entries', log.list.length]]
  for (const [key, label] of Object.entries(kinds)) {
    const total = log.list.filter(row => row.type === key).length
    if (total) menu.push([key, label, total])
  }
  const body = `<div class="subintro"><div><h1>External <em>record</em></h1>
    <p>${description}</p></div>${report(tree)}</div>
    <details class="policy"><summary>What counts as evidence?</summary>
    <p>Each entry links a public source to a specific result and revision. A <strong>citation</strong> names the work.
    <strong>Subsequent use</strong> relies on the result in another argument.
    Each work appears once, even when it cites multiple notes.</p>
    <p>An <strong>independent confirmation</strong> requires a separate argument or reproduction with an explicit scope.
    A <strong>Lean replay</strong> records an external machine check we requested. It covers the named declarations alone.
    It cannot establish novelty or whether the formal statement captures the intended question.</p>
    <p><strong>Is It Solved review status</strong> records the service’s verdict for a specific manuscript version. It does not establish human peer review or a separate proof.</p>
    <p>Dates refer to the source revision or receipt, in UTC. Coverage is incomplete. Inclusion does not imply peer review.
    To add evidence or a correction, open a public GitHub issue with the exact claim, revision, author, date and link.
    We check the source before adding it here. ${link(base + 'record.json', 'Download the public record (JSON)')}.</p></details>
    <form data-directory class="directory record-list">
    <div class="enhance" hidden>${searchBox('Search results, authors or receipts')}
    <div class="tabstrip">${tabs(menu)}${countText}</div></div>
    ${[...log.works, ...log.checks].map(r => record(ctx,r)).join('')}
    ${noMatches}</form>
    <p class="dim">${log.works.filter(r => r.type === 'confirmation').length} independent confirmations and ${log.works.filter(r => r.type === 'correction').length} corrections logged.
    Missing entries can be reported through ${link('https://github.com/vzhu08/math-results/issues', 'GitHub Issues')}.</p>`
  return layout(tree, { title:'External record', url:base + 'record/', section:'External record', description, body })
}
