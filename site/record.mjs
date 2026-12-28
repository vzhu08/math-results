import assert from 'node:assert/strict'
import { repo } from './catalog.mjs'
import { sourceLink } from './cite.mjs'

export const kinds = {
  use: 'Subsequent use', citation: 'Citation', confirmation: 'Independent confirmation',
  correction: 'Correction', replay: 'Lean replay',
  'journal-review': 'Is It Solved review status'
}

function receipt(r) {
  assert.match(r.id, /^[a-f0-9]{12}$/)
  assert.match(r.subdir, /^results\/[\w-]+(?:\/[\w-]+)*$/)
  assert(Array.isArray(r.theorems) && r.theorems.length && r.theorems.every(s => typeof s === 'string' && s.trim()))
  assert.equal(new Set(r.theorems).size, r.theorems.length)
  return {
    ...r, type: 'replay', by: 'Is It Solved', targets: [r.subdir.split('/').slice(0, 2).join('/') + '/README.md'],
    source: 'https://isitsolved.com/lean/receipts/' + r.id,
    description: `External Lean build requested by the project. The receipt covers ${r.theorems.length === 1 ?
      'only the named declaration' : 'only the ' + r.theorems.length + ' named declarations'} at this revision.`
  }
}

export function records({ read }, { byTarget }) {
  const works = JSON.parse(read('site/records.json'))
  const checks = JSON.parse(read('site/receipts.json')).map(receipt)
  const ids = new Set(), sources = new Set()
  for (const row of works) {
    assert(Object.hasOwn(kinds, row.type) && row.type !== 'replay')
    assert(!row.subdir && !row.theorems)
  }
  for (const r of [...works, ...checks]) {
    assert.match(r.id, /^[a-z0-9-]+$/)
    assert(!ids.has(r.id), 'Duplicate ID ' + r.id)
    ids.add(r.id)
    assert.match(r.date, /^\d{4}-\d{2}-\d{2}$/)
    assert.equal(new Date(r.date).toISOString().slice(0, 10), r.date)
    assert.match(r.commit, /^[0-9a-f]{40}$/)
    assert([r.title, r.by, r.description].every(s => typeof s === 'string' && s.trim()))
    assert(Array.isArray(r.targets) && r.targets.length > 0 && r.targets.every(t => byTarget.has(t)))
    assert.equal(new Set(r.targets).size, r.targets.length)
    if (r.material) assert.match(r.material, /^(?:results|observations|conjectures)\/[\w/-]+\.(?:pdf|tex|md)$/)
    for (const link of [r.source, ...(r.reference ? [r.reference] : [])]) {
      const url = new URL(link)
      assert(url.protocol === 'https:' && !url.username && !url.password)
    }
    const source = r.source.split('#')[0]
    assert(!sources.has(source), 'Combine repeated references to ' + source)
    sources.add(source)
  }
  const list = [...works, ...checks].sort((a, b) => b.date.localeCompare(a.date))
  // A project aggregates records on its children. A sibling or a project-wide
  // receipt is never promoted to evidence for a particular companion result.
  const forEntry = entry => list.filter(r => r.targets.some(t =>
    t === entry.target || byTarget.get(t).parent === entry.target))
  return { list, works, checks, forEntry }
}

export function reportLink(sha, entry) {
  const subject = entry ? entry.title : 'Mathematical results catalog'
  const url = new URL(repo + '/issues/new')
  url.searchParams.set('title', 'External evidence or correction — ' + subject)
  url.searchParams.set('body', [
    'Result and version: ' + (entry ? sourceLink(sha, entry.target) : ''),
    'Type (confirmation, citation, use, correction or Lean replay): ',
    'Public source, authors and date: ', 'Exact claim, theorem or page: ',
    'What was checked, used or disputed? Include any limitations and your connection to the work.',
    '', 'This issue is public. Please omit private correspondence and unpublished material.'
  ].join('\n\n'))
  return url.href
}
