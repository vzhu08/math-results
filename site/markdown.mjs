import MarkdownIt from 'markdown-it'
import katex from 'katex'
import { base, resolve, route } from './catalog.mjs'
import { sourceLink } from './cite.mjs'

export const escape = s => String(s).replaceAll('&', '&amp;').replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;').replaceAll('"', '&quot;').replaceAll("'", '&#39;')
export const slug = title => title.replace(/\[([^\]]+)\]\([^)]+\)/g, '$1').trim().toLowerCase()
  .replace(/[^\p{L}\p{N}_ -]/gu, '').replaceAll(' ', '-')
export const plain = text => text.replace(/\[([^\]]+)\]\([^)]+\)/g, '$1')
  .replaceAll('\\pi', 'π').replace(/[$`*]/g, '').replace(/\s+/g, ' ').trim()

function mathInline(state, silent) {
  const pos = state.pos, s = state.src
  if (s[pos] !== '$') return false
  const mark = s[pos + 1] === '`' ? '$`' : s[pos + 1] === '$' ? '$$' : '$'
  const start = pos + mark.length
  const close = mark === '$`' ? '`$' : mark
  let end = s.indexOf(close, start)
  while (end > start && s[end - 1] === '\\') end = s.indexOf(close, end + 1)
  if (end < 0 || end >= state.posMax) return false
  if (!silent) state.push(mark === '$$' ? 'display_math' : 'inline_math', '', 0).content = s.slice(start, end)
  state.pos = end + mark.length
  return true
}

function mathBlock(state, start, end, silent) {
  const line = i => state.src.slice(state.bMarks[i] + state.tShift[i], state.eMarks[i]).trim()
  if (line(start) !== '$$') return false
  let stop = start + 1
  while (stop < end && line(stop) !== '$$') stop++
  if (stop === end) throw new Error(`Unclosed display in ${state.env.source} at line ${start + 1}`)
  if (silent) return true
  const token = state.push('display_math', '', 0)
  token.content = state.getLines(start + 1, stop, state.blkIndent, false)
  token.block = true
  token.map = [start, stop + 1]
  state.line = stop + 1
  return true
}

// Only the explicit empty anchors used in the repository may pass through as HTML.
function anchor(state, silent) {
  if (state.src[state.pos] !== '<') return false
  const m = /^<a (?:name|id)="([\w-]+)"><\/a>/.exec(state.src.slice(state.pos))
  if (!m) return false
  if (!silent) state.push('anchor', '', 0).content = m[1]
  state.pos += m[0].length
  return true
}

export function markdown(tree) {
  const md = new MarkdownIt({ html: false })
  const rules = md.renderer.rules
  const directories = new Set()
  for (const file of tree.files) {
    const parts = file.split('/')
    while (parts.pop() && parts.length) directories.add(parts.join('/'))
  }
  function href(source, url) {
    if (/^(https?:|mailto:)/i.test(url)) return url
    const [file, fragment] = resolve(source, decodeURI(url)).split('#')
    const tail = fragment ? '#' + fragment : ''
    if (!file || file.startsWith('../')) throw new Error(`Unsafe link ${url} in ${source}`)
    if (tree.data.has(file)) {
      if (file.endsWith('.md')) return route(file) + tail
      if (/\.(pdf|tex)$/.test(file)) return base + file + tail
    }
    if (tree.files.has(file)) return sourceLink(tree.sha, file + tail)
    if (directories.has(file.replace(/\/$/, ''))) return sourceLink(tree.sha, file + tail, 'tree')
    throw new Error(`Unresolved link in ${source}: ${url} -> ${file}`)
  }
  function math(token, env) {
    const displayMode = token.type !== 'inline_math'
    try {
      return katex.renderToString(token.content.trim(), {
        displayMode, throwOnError: true, strict: 'ignore', trust: false, maxSize: 100, maxExpand: 1000
      })
    } catch (err) {
      throw new Error(`${env.source} – ${err.message} in ${token.content.slice(0, 100)}`)
    }
  }
  md.inline.ruler.before('escape', 'math', mathInline)
  md.inline.ruler.before('html_inline', 'anchor', anchor)
  md.block.ruler.before('fence', 'math', mathBlock, { alt: ['paragraph', 'list', 'blockquote'] })
  rules.anchor = (tokens, i) => `<span id="${tokens[i].content}"></span>`
  rules.inline_math = rules.display_math = (tokens, i, _, env) => math(tokens[i], env)
  const fence = rules.fence
  rules.fence = (tokens, i, options, env, renderer) => tokens[i].info.trim() === 'math'
    ? math(tokens[i], env) : fence(tokens, i, options, env, renderer)
  rules.link_open = (tokens, i, options, env, renderer) => {
    tokens[i].attrSet('href', href(env.source, tokens[i].attrGet('href')))
    return renderer.renderToken(tokens, i, options)
  }
  rules.image = () => { throw new Error('Review and package any new image before publishing it') }
  rules.table_open = () => '<div class="scroll-table"><table>'
  rules.table_close = () => '</table></div>'
  rules.heading_open = (tokens, i, options, env, renderer) => {
    const id = slug(tokens[i + 1].content)
    let unique = id, seq = 1
    while (env.ids.has(unique)) unique = id + '-' + seq++
    env.ids.add(unique)
    tokens[i].attrSet('id', unique)
    if (tokens[i].tag === 'h2') env.headings.push({ id: unique, text: plain(tokens[i + 1].content) })
    return renderer.renderToken(tokens, i, options)
  }
  return {
    href,
    inline: (source, text) => md.renderInline(text, { source }),
    article(source) {
      const env = { source, ids: new Set(), headings: [] }
      const tokens = md.parse(tree.read(source), env)
      const title = tokens[1].content
      const body = md.renderer.render(tokens, md.options, env)
      return { title, body, headings: env.headings }
    }
  }
}
