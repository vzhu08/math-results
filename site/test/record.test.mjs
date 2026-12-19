import { test } from 'node:test'
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { catalog, snapshot, root } from '../catalog.mjs'
import { records, reportLink } from '../record.mjs'

const tree = snapshot(), index = catalog(tree)
const input = { read: name => readFileSync(root + name, 'utf8') }
const data = records(input, index)
const evidence = file => data.forEntry(index.byTarget.get('results/eulerian-orientations/' + file + '.md'))

test('source and checked revisions contain the linked files and proof directories', () => {
  const objects = data.list.flatMap(r => [r.subdir, r.material, ...r.targets].filter(Boolean)
    .map(path => r.commit + ':' + path.split('#')[0]))
  const found = execFileSync('git', ['cat-file', '--batch-check=%(objecttype)'], {
    cwd: root, input: objects.join('\n') + '\n', encoding: 'utf8'
  }).trim().split('\n')
  assert.equal(found.length, objects.length)
  found.forEach((type, i) => assert.match(type, /^(tree|blob)$/, objects[i]))
})

test('one source can cite two notes while counting only once per project', () => {
  assert.equal(evidence('README').filter(r => r.id === 'weighted-cycles-ice').length, 1)
  assert(evidence('PORTS').some(r => r.id === 'weighted-cycles-ice'))
  assert(!evidence('PORTS').some(r => r.id === 'random-covers-ice'))
  assert(evidence('CONJECTURE-A').some(r => r.type === 'use'))
  assert(!evidence('CONJECTURE-A').some(r => r.id === 'd78bc03e8198'))
  const link = new URL(reportLink(tree.sha, index.byTarget.get('results/eulerian-orientations/PORTS.md')))
  assert.equal(link.pathname, '/vzhu08/math-results/issues/new')
  assert(link.searchParams.get('body').includes(tree.sha + '/results/eulerian-orientations/PORTS.md'))
})

test('reject malformed, missing or duplicate evidence', () => {
  const row = data.works[0]
  for (const change of [{ type: 'replay' }, { source: 'javascript:bad' }, { targets: ['missing'] },
    { commit: 'main' }, { date: '2026-02-30' }, { description: '' }, { id: data.works[1].id }]) {
    assert.throws(() => records({
      read: name => name.endsWith('records.json') ? JSON.stringify([{ ...row, ...change }, ...data.works.slice(1)]) : input.read(name)
    }, index))
  }
})
