// Read public receipts on demand. Never submit work or write to the record.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const requested = process.argv.slice(2)
const saved = JSON.parse(readFileSync(new URL('receipts.json', import.meta.url)))
const ids = requested.length ? requested : saved.map(r => r.id)
for (const id of ids) {
  assert.match(id, /^[a-f0-9]{12}$/)
  const url = 'https://isitsolved.com/api/lean/receipts/' + id
  const res = await fetch(url, { signal: AbortSignal.timeout(30000) })
  assert(res.ok, `Failed to read ${url}: ${res.status}`)
  const r = await res.json()
  assert.equal(r.id, id)
  assert.equal(r.repo, 'vzhu08/math-results')
  assert.equal(r.status, 'done', id)
  assert.equal(r.verdict, 'ACCEPTED', id)
  assert.deepEqual([...r.theorems].sort(), Object.keys(r.summary.statements).sort(), id)
  const row = {
    id, date: new Date(r.done_at).toISOString().slice(0,10),
    subdir: r.subdir, commit: r.commit_sha,
    title: r.title.replace(/ — Lean verification$/, ''), theorems: r.theorems
  }
  const existing = saved.find(x => x.id === id)
  if (existing) {
    assert.deepEqual(row, existing, 'Review receipt ' + id + ' against its source')
    const count = row.theorems.length
    console.log(`${id} · ${count} declaration${count === 1 ? '' : 's'} · ${row.subdir}`)
  } else {
    console.log(JSON.stringify(row, null, 2))
  }
}
