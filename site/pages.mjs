// Manual deployment from a complete clone. No credentials go into the output.
// This always revalidates the build. Only --publish contacts the remote.
import './check.mjs'
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { randomUUID, createHash } from 'node:crypto'
import { root, base, repo } from './catalog.mjs'

const publish = process.argv[2] === '--publish'
assert.deepEqual(process.argv.slice(2), publish ? ['--publish'] : [])
const work = join(root, 'site')
const out = join(work, 'dist', base)
const { source, files } = JSON.parse(readFileSync(join(work, '.cache/build.json')))
function git(args, options = {}) {
  return execFileSync('git', args, { cwd: root, encoding: 'utf8', maxBuffer: 128 * 1024 ** 2, ...options })
}
function clean() {
  assert.equal(git(['rev-parse','HEAD']).trim(), source)
  assert.equal(git(['status','--porcelain']).trim(), '', 'Commit the reviewed source and rebuild first')
}
if (publish) clean()
const remote = 'origin', ref = 'refs/heads/gh-pages'
const gitDir = git(['rev-parse','--absolute-git-dir']).trim()
const entries = Object.keys(files).sort()
// Use a fresh private index, never the author's staging area. Add only the
// explicit list of files hashed by the builder. Disable checkout conversions.
function stage(args, input) {
  return git(['--git-dir=' + gitDir, '--work-tree=' + out, '-c', 'core.autocrlf=false', ...args],
    { cwd:out, env, input })
}
const env = { ...process.env, GIT_INDEX_FILE: join(work, '.cache', randomUUID() + '.index') }
stage(['--literal-pathspecs','add','--pathspec-from-file=-','--pathspec-file-nul'], entries.join('\0') + '\0')
const tree = stage(['write-tree']).trim()
const rows = git(['ls-tree','-r',tree]).trimEnd().split('\n').map(row => {
  const [, id, name] = row.match(/^100644 blob ([a-f0-9]+)\t(.+)$/) || []
  assert(id && name, row)
  return { id, name }
})
assert.deepEqual(rows.map(r => r.name).sort(), entries)
const bytes = git(['cat-file','--batch'], { input:rows.map(r => r.id + '\n').join(''), encoding:null })
let pos = 0
for (const { id, name } of rows) {
  const start = bytes.indexOf(10, pos) + 1
  const [sha, type, size] = bytes.toString('ascii', pos, start-1).split(' ')
  assert.equal(sha, id)
  assert.equal(type, 'blob')
  pos = start + Number(size) + 1
  assert.equal(createHash('sha256').update(bytes.subarray(start, pos-1)).digest('hex'), files[name], name)
}
assert.equal(pos, bytes.length)
console.log(`Validated ${entries.length} published files in Git tree ${tree}.`)
if (publish) {
  const origins = [repo, repo + '.git', 'git@github.com:vzhu08/math-results.git']
  for (const args of [[], ['--push']]) {
    assert(origins.includes(git(['remote','get-url','--all',...args,remote]).trim()), 'Unexpected remote')
  }
  function refs() {
    return Object.fromEntries(git(['ls-remote',remote,'refs/heads/main',ref]).trim().split('\n')
      .map(line => line.split('\t').reverse()))
  }
  const before = refs(), old = before[ref]
  assert.equal(before['refs/heads/main'], source, 'Only deploy the current public main')
  if (old) git(['fetch','--no-tags',remote,ref])
  if (old && git(['rev-parse',old + '^{tree}']).trim() === tree) {
    console.log('This exact tree is already on gh-pages.')
  } else {
    clean()
    const commit = git(['-c','user.name=Vincent Zhu','-c','user.email=214399855+vzhu08@users.noreply.github.com',
      'commit-tree',tree,...(old ? ['-p',old] : []),'-m','Publish the mathematical catalog at ' + source]).trim()
    assert.deepEqual(refs(), before, 'Remote changed during preparation')
    git(['push',remote,commit + ':' + ref], { stdio:'inherit' })
    assert.equal(refs()[ref], commit)
    console.log('Published gh-pages commit ' + commit)
  }
} else {
  console.log('Local validation only. Use npm run pages -- --publish after publishing the source to main.')
}
