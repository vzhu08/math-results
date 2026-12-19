import { test } from 'node:test'
import assert from 'node:assert/strict'
import { markdown, slug } from '../markdown.mjs'
import { snapshot, base } from '../catalog.mjs'

const tree = snapshot(), md = markdown(tree)
test('renders math, including escaped dollars in the word-separation alphabet', () => {
  const { body } = md.article('results/word-separation/LENGTH.md')
  assert(body.includes('W=\\$w\\$'))
  assert(body.includes('\\{0,1,\\#,\\$\\}'))
  const sample = md.inline('README.md', '`code` and $`x^2`$ or $y=1$')
  assert.equal(sample.split('<math ').length, 3)
  assert(sample.includes('<code>code</code>'))
  assert.throws(() => md.inline('README.md', '$\\BadMath$'), /README.md/)
})

test('local links resolve under the project URL, other evidence is pinned', () => {
  const name = 'results/eulerian-orientations/README.md'
  assert.equal(md.href(name, '#verification'), base + 'results/eulerian-orientations/#verification')
  assert.equal(md.href(name, 'paper.pdf'), base + 'results/eulerian-orientations/paper.pdf')
  assert(md.href(name, 'CircuitDescent.lean').includes('/blob/' + tree.sha + '/results/'))
  assert.throws(() => md.href(name, '../../../secrets'))
  assert.equal(slug('A [test](page.md) – on $x$'), 'a-test--on-x')
})

test('raw HTML is inert except empty named anchors', () => {
  const note = md.inline('README.md', '<a name="old"></a> <script>1</script> [bad](javascript:foo)')
  assert(note.includes('<span id="old"></span>'))
  assert(!note.includes('<script>'))
  assert(!note.includes('href='))
})
