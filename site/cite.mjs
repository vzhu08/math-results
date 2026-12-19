import { repo, base } from './catalog.mjs'

export const sourceLink = (sha, path, kind = 'blob') => `${repo}/${kind}/${sha}/${path}`
export const bibPath = entry => `${base}cite/${entry.key}.bib`

function texTitle(value) {
  return value.split(/(\$[^$]+\$)/).map((part, i) => i % 2 ? part : part
    .replace(/([#&_{}%])/g, '\\$1')
    .replaceAll('’', "'").replaceAll('–', '--').replaceAll('—', '---')
    .replaceAll('10¹⁰⁰', '$10^{100}$')).join('')
}

export function bib(item, { sha, date }, { byTarget }) {
  const kind = item.file ? (item.illustrated ? 'Illustrated note' : 'Preprint') : 'Research note'
  const label = item.companion ? byTarget.get(item.parent).title + ': ' + item.title : item.title
  const url = sourceLink(sha, item.target || item.file)
  return `@misc{${item.key},
  author = {Zhu, Vincent},
  title = {{${texTitle(label)}}},
  year = {${date.slice(0, 4)}},
  howpublished = {Mathematical results catalog},
  note = {${kind}. Research directed by Vincent Zhu with AI assistance. Catalog snapshot ${date}, revision ${sha.slice(0, 12)}},
  url = {${url}}
}
`
}

export function citations(tree, index) {
  const items = [...index.entries, ...index.papers]
  const files = new Map(items.map(item => [bibPath(item), bib(item, tree, index)]))
  if (files.size !== items.length) throw new Error('Duplicate BibTeX key')
  files.set(base + 'citations.bib', [...files.values()].join('\n'))
  return files
}
