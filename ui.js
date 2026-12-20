function normal(s) {
  return s.toLowerCase().normalize('NFKD').replace(/\p{M}/gu, '')
    .replace(/['’]/g, '').replace(/[^\p{L}\p{N}]+/gu, ' ').trim()
}

function directory(form) {
  const $ = selector => form.querySelector(selector)
  const controls = [...form.querySelectorAll('input,select')]
  const tabs = [...form.querySelectorAll('[data-view]')]
  const items = [...form.querySelectorAll('[data-item]')].map(row => ({
    row, meta: row.dataset, text: normal(row.textContent + ' ' + row.dataset.keywords)
  }))
  const q = $('input'), more = $('.more')
  let view = 'all', limit = 20
  const matchesType = meta => {
    if (!more) return view === 'all' || view === meta.kind
    if (view === 'papers') return meta.kind === 'paper'
    if (meta.kind === 'paper') return false
    if (view === 'featured') return meta.feature === 'true'
    return view === 'all' || view === meta.kind + 's'
  }
  function draw(write = true) {
    const terms = normal(q.value).split(' ').filter(Boolean)
    const subject = form.elements.subject?.value
    const evidence = form.elements.evidence?.value
    let count = 0
    for (const { row, meta, text } of items) {
      const match = matchesType(meta) && (!subject || subject === meta.subject) &&
        (!evidence || meta.evidence.split(' ').includes(evidence)) && terms.every(word => text.includes(word))
      if (match) count++
      row.hidden = !match || (!!more && count > limit)
    }
    $('kbd').hidden = !!q.value
    $('[data-clear]').hidden = !q.value
    for (const tab of tabs) tab.setAttribute('aria-pressed', String(tab.dataset.view === view))
    $('.empty').hidden = count > 0
    if (more) {
      more.hidden = count <= limit
      if (!more.hidden) $('[data-more]').firstChild.textContent = 'Show ' + Math.min(count - limit, 20) + ' more '
    }
    $('.count').textContent = (more && count > limit ? '1–' + limit + ' of ' : '') +
      count + (count === 1 ? ' entry' : ' entries')
    if (!write) return
    const url = new URL(location.href)
    url.search = ''
    url.hash = ''
    if (view !== 'all') url.searchParams.set('view', view)
    if (more && limit > 20) url.searchParams.set('limit', limit)
    for (const input of controls) if (input.value.trim()) url.searchParams.set(input.name, input.value.trim())
    history.replaceState(null, '', url)
  }
  function restore() {
    const params = new URLSearchParams(location.search)
    for (const input of controls) {
      input.value = params.get(input.name) || ''
      if (input.tagName === 'SELECT' && input.selectedIndex < 0) input.selectedIndex = 0
    }
    view = tabs.find(t => t.dataset.view === params.get('view'))?.dataset.view || 'all'
    limit = Math.min(Math.max(parseInt(params.get('limit'), 10) || 20, 20), items.length)
    draw(false)
  }
  form.addEventListener('input', () => { limit = 20; draw() })
  form.addEventListener('submit', e => { e.preventDefault(); draw() })
  form.addEventListener('reset', e => {
    e.preventDefault()
    for (const input of controls) input.value = ''
    view = 'all'
    limit = 20
    draw()
    q.focus()
  })
  for (const tab of tabs) tab.addEventListener('click', () => {
    view = tab.dataset.view
    limit = 20
    draw()
  })
  $('[data-clear]').addEventListener('click', () => { q.value = ''; draw(); q.focus() })
  $('[data-more]')?.addEventListener('click', () => {
    const previous = limit
    limit += 20
    draw()
    form.querySelectorAll('[data-item]:not([hidden]) h2 a')[previous]?.focus({ preventScroll: true })
  })
  document.addEventListener('keydown', e => {
    if (e.key === '/' && !e.ctrlKey && !e.metaKey && !e.altKey && !controls.includes(e.target)) {
      e.preventDefault()
      q.focus()
    }
  })
  window.addEventListener('pageshow', restore)
  restore()
  $('.enhance').hidden = false
}

for (const form of document.querySelectorAll('[data-directory]')) directory(form)
for (const button of document.querySelectorAll('[data-copy]')) {
  button.hidden = false
  const status = button.querySelector('span')
  const code = button.closest('.cite').querySelector('code')
  let timer
  button.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(code.textContent)
      status.textContent = 'Copied'
    } catch {
      const range = document.createRange()
      range.selectNodeContents(code)
      const selection = window.getSelection()
      selection.removeAllRanges()
      selection.addRange(range)
      status.textContent = 'Selected for copying'
    }
    clearTimeout(timer)
    timer = setTimeout(() => { status.textContent = 'Copy BibTeX' }, 2800)
  })
}
