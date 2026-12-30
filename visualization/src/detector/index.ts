import {splice} from './splice'
import type {Context, View} from '../scene'
import {probes} from './probe'
import './detector.css'

export default function mount(ctx: Context): View {
  const root = document.createElement('div')
  root.className = 'r54-scene'
  ctx.overlay.append(root)
  const panel = document.createElement('div')
  panel.className = 'r54-analysis'
  ctx.panel.append(panel)
  const title = ctx.stage.querySelector('h1')!
  const deck = ctx.stage.querySelector('#deck')!
  const original = title.textContent
  ctx.tools.innerHTML = `<div class="segments">
      <button data-exp="0" class="active">${original}</button>
      <button data-exp="1">Band cut</button>
    </div>
    <button class="r54-reset">Reset</button>`
  let active = -1
  let session = new AbortController()
  let child: ReturnType<typeof probes>
  let width = ctx.stage.clientWidth, height = ctx.stage.clientHeight
  let center = width / 2
  function layout() {
    const rect = ctx.stage.getBoundingClientRect()
    const top = ctx.tools.getBoundingClientRect().bottom - rect.top
    const margin = Math.max(10,ctx.tools.getBoundingClientRect().left - rect.left)
    const narrow = width <= 900
    root.style.left = margin + 'px'
    root.style.top = (top + (height >= 670 ? 24 : 13)) + 'px'
    root.style.width = Math.max(1, center * 2 - margin - (narrow ? 17 : 26)) + 'px'
    root.style.bottom = (height < 660 ? 92 : 113) + 'px'
    child?.resize()
  }
  function select(mode: number) {
    if (mode === active) return
    active = mode
    session.abort()
    session = new AbortController()
    title.textContent = mode ? 'Band cut' : original
    document.title = 'Automata · ' + title.textContent
    deck.textContent = mode ? 'Two ways to evolve a single strip' : 'One train, eight cells, a single moment'
    ctx.tools.querySelectorAll('button[data-exp]').forEach((b,i) => {
      b.classList.toggle('active',i === mode)
      b.setAttribute('aria-pressed', String(i === mode))
    })
    ctx.panel.parentElement!.scrollTop = 0
    if (!mode) ctx.share()
    child = (mode ? splice : probes)(ctx,root,panel,session.signal)
    layout()
  }
  ctx.tools.addEventListener('click', e => {
    const button = (e.target as HTMLElement).closest('button')
    if (button?.dataset.exp) select(Number(button.dataset.exp))
    if (button?.classList.contains('r54-reset')) child.resetView()
  }, {signal:ctx.signal})
  select(ctx.rule===2254||ctx.rule===1841 ? 1 : 0)
  const observer = new ResizeObserver(layout)
  observer.observe(ctx.tools)
  document.fonts.ready.then(() => { if (!ctx.signal.aborted) layout() })
  return {
    frame() {child.frame()},
    resize(w,h,cx) {width=w; height=h; center=cx; layout()},
    dispose() { observer.disconnect(); session.abort(); root.remove(); panel.remove() },
    zoom(factor) {child.zoom(factor)},
    resetView() {child.resetView()},
  }
}
