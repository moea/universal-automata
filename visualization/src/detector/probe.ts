import type {Context} from '../scene'
import {alignments, flight, makeProgram, TARGET, type Program} from './flight'
import {clamp, CROSSING, diagramLayout, drawBackground, drawSample, fmt,
  LAST, setup, signed, type Bounds} from './diagram'

function bitRow(title: string, actual: boolean) {
  return `<div class="r54-bits"><span class="name">${title}</span>` +
    ['0','100','10','10'].map(s => `<div class="bit-group ${actual ? 'read' : 'ref'}">` +
      [...s].map(b => `<span>${b}</span>`).join('') + '</div>').join('') + '</div>'
}

function inspector() {
  return `<div class="section">
    <div class="row"><span class="label">Probe readings</span><span class="r54-status"></span></div>
    <div role="group" aria-label="Observed and required bits">
      ${bitRow('Seen', true)}${bitRow('Target', false)}
    </div>
    <p class="explain"></p>
  </div>
  <div class="section">
    <div class="row"><span class="label">Step / shift</span><output class="value delta" for="probe-shift"></output></div>
    <div class="segments candidates" role="group" aria-label="Matching train alignments">${alignments.filter(o=>o.pass).map(o=>
      `<button data-alignment="${o.s}" title="Sample step ${CROSSING + o.s} at shift ${signed(o.z)}">${CROSSING + o.s} / ${signed(o.z)}</button>`
    ).join('')}</div>
    <div class="row"><span class="label">Program phase</span><output class="value phase" for="probe-phase"></output></div>
    <div class="segments presets">
      <button data-preset="98">98 · halt</button>
      <button data-preset="92">92 · near miss</button>
    </div>
    <div class="row"><span class="label">Marker</span><span class="value reach"></span></div>
    <div class="segments"><button data-short="1">Short marker</button><button data-short="0">Original</button></div>
    <div class="row"><span class="label">Span in cells</span><span class="value length"></span></div>
  </div>
  <details class="panel-fold"><summary>Adjust shift and phase</summary>
    <label for="probe-shift">Probe shift</label>
    <div class="row r54-adjust">
      <button data-nudge="-1" aria-label="Shift west by one cell">−</button>
      <input id="probe-shift" type="range" step="1" min="-3" max="13" value="0">
      <button data-nudge="1" aria-label="Shift east by one cell">+</button>
    </div>
    <label for="probe-phase">Program phase</label>
    <div class="row r54-adjust">
      <button data-phase="-1" aria-label="Previous program phase">−</button>
      <input id="probe-phase" type="range" min="0" max="395" value="98">
      <button data-phase="1" aria-label="Next program phase">+</button>
    </div>
  </details>
  <details class="panel-fold"><summary>How to read the diagram</summary>
      <p>At the crossing, phases 92 and 98 agree on seven probes. Only the distant marker distinguishes them. Changing one production brings it closer, leaving the other probes in place.</p>
      <p>Time runs down. The train travels west past a stationary bank. Four windows show simultaneous samples across the same row. Double slashes mark omitted space.</p>
      <div class="legend" style="--swatch:#8aefca">Live station cells against the ether</div>
      <div class="legend" style="--swatch:#faeac5">Live train cells against the ether</div>
      <div class="legend" style="--swatch:#25404a">Live background cells</div>
      <div class="legend" style="--swatch:#ffb762">A probe disagrees with its target</div>
      <p>A filled ring reads 1. An empty ring reads 0. A matching ring is mint. The numbers above the train mark its two endpoints at step 32. The probe pairs lie at −4 and 0 cells from the leading end, −7 and +1 from the trailing end.</p>
      <p class="station-data tiny"></p>
      <p>This is a local replay of a free flight from Paper III §4. Step 32 is the midpoint crossing. The 68 trials compare only the four end probes. The proof also excludes false matches during collisions and in the other possible station layouts.</p>
  </details>`
}

function matrix() {
  const columns = Array.from({length:17}, (_, i) => `<span>${i-3}</span>`).join('')
  return `<div class="r54-map-copy">
      <h3>Four alignments out of 68 <span class="r54-mobile-result"></span></h3>
      <p>Choose a mint square. Both train ends match. Does the station agree?</p>
    </div>
    <div class="r54-grid" role="group" aria-label="Train tests by step and horizontal shift">
      <span title="Step down, shift across">↓→</span>${columns}
      ${alignments.map(({s,z,ends,pass},i) => {
        const title = `Step ${CROSSING + s}, shift ${signed(z)}. Train ${ends} ${pass ? 'matches' : 'fails'}`
        return (z === -3 ? `<span>${CROSSING+s}</span>` : '') +
          `<button class="${pass ? 'pass' : ''}" title="${title}" aria-label="${title}" data-trial="${i}"></button>`
      }).join('')}
    </div>`
}

export function probes(ctx: Context, root: HTMLElement, panel: HTMLElement, signal: AbortSignal) {
  const clock = ctx.clock
  Object.assign(clock, {tick:CROSSING, max:LAST, playing:false, hz:5, loop:true, unit:'Step'})
  ctx.hint('Click a row to sample it  ·  Drag horizontally to shift all eight probes')
  root.innerHTML = `<div class="r54-plot"><canvas></canvas>
    <canvas tabindex="0" aria-label="Rule 54 spacetime. Select a time with vertical movement, shift probes horizontally."></canvas>
    <div class="r54-tip" hidden></div></div><div class="r54-map">${matrix()}</div>`
  panel.innerHTML = inspector()
  const get = <T extends HTMLElement = HTMLElement>(selector: string) => panel.querySelector<T>(selector)!
  const [background, canvas] = root.querySelectorAll('canvas')
  const tooltip = root.querySelector<HTMLElement>('.r54-tip')!
  const actualBits = panel.querySelectorAll<HTMLElement>('.read span')
  const trials = root.querySelectorAll<HTMLButtonElement>('button[data-trial]')
  const candidates = panel.querySelectorAll<HTMLButtonElement>('[data-alignment]')
  const shiftInput = get<HTMLInputElement>('#probe-shift')
  const phaseInput = get<HTMLInputElement>('#probe-phase')
  const stationInfo = get('.station-data')
  const options: Program[] = [makeProgram(false), makeProgram(true)]
  const good = alignments.filter(a => a.pass)
  let program = options[1]
  let phase = 98, sample = flight(program,phase)
  let shift = 0, zoom = 1, w = 0, h = 0, previous = -1
  let layout: Bounds
  const state = () => ({flight:sample, tick: clock.tick, shift, program})
  const explain = get('.explain')
  const status = get('.r54-status')
  const mobileStatus = root.querySelector<HTMLElement>('.r54-mobile-result')!

  function selectButton(button: HTMLButtonElement, on: boolean) {
    button.classList.toggle('active', on)
    button.setAttribute('aria-pressed', String(on))
  }

  function render() {
    if (previous === clock.tick || !w || !h) return
    previous = clock.tick
    const bits = sample.bits(shift,clock.tick - CROSSING)
    drawSample(setup(canvas,w,h), w, h, layout, state())
    let count = 0
    actualBits.forEach((b,i) => {
      b.textContent = bits[i]
      b.classList.toggle('miss', bits[i] !== TARGET[i])
      count += Number(bits[i] === TARGET[i])
    })
    status.textContent = `${count} / 8 match`
    status.classList.toggle('fail', count < 8)
    mobileStatus.textContent = count === 8 ? '8/8 · halt' : `${count}/8 match`
    mobileStatus.classList.toggle('fail', count < 8)
    explain.textContent = count === 8
      ? 'Halt signal. At phase 98, the queue reads 1.'
      : bits.slice(4) !== '1010' ? 'Both train ends must read 10. Try a preset below.'
      : bits.slice(1,4) !== '100' ? `The station reads ${bits.slice(1,4)}. It must read 100.`
      : `The marker reads 1 at phase ${phase}, ruling out a halt.`
    const chosen = (clock.tick - CROSSING)*17 + shift+3
    trials.forEach((b,i) => {
      b.classList.toggle('picked', i === chosen)
      b.tabIndex = i === (chosen >= 0 && chosen < 68 ? chosen : 3) ? 0 : -1
    })
    candidates.forEach((b,i) => selectButton(b, clock.tick === good[i].s + CROSSING && shift === good[i].z))
    shiftInput.value = String(shift)
    shiftInput.style.setProperty('--r54-progress', (shift+3)/16*100+'%')
    get('.delta').textContent = `${clock.tick} / ${signed(shift)}`
    get<HTMLButtonElement>('[data-nudge="-1"]').disabled = shift === -3
    get<HTMLButtonElement>('[data-nudge="1"]').disabled = shift === 13
  }
  function redraw() {
    tooltip.hidden = true
    w = canvas.clientWidth
    h = canvas.clientHeight
    if (!w || !h) return
    layout = diagramLayout(w,h,zoom)
    drawBackground(setup(background,w,h),layout,state())
    previous = -1
    render()
  }
  function rebuild() {
    sample = flight(program,phase)
    phaseInput.value = String(phase)
    phaseInput.style.setProperty('--r54-progress', phase/395*100+'%')
    get('.phase').textContent = String(phase)
    get('.reach').textContent = `${fmt(program.index)} slots`
    get('.length').textContent = fmt(program.span)
    stationInfo.textContent = `Marker ${sample.word.toUpperCase()} · bit ${program.bit + 1} from the left`
    for (const b of panel.querySelectorAll<HTMLButtonElement>('[data-preset]')) {
      selectButton(b, phase === Number(b.dataset.preset))
    }
    for (const b of panel.querySelectorAll<HTMLButtonElement>('[data-short]')) {
      selectButton(b, Number(b.dataset.short) === Number(program.short))
    }
    redraw()
  }
  function pick(x: number,t: number) {
    clock.playing = false
    clock.tick = clamp(t,0,LAST)
    shift = clamp(x,-3,13)
    previous = -1
    render()
  }
  function testCase(index: number) {
    const {s,z} = alignments[index]
    pick(z,s+CROSSING)
  }
  trials.forEach((b,i) => {
    b.addEventListener('click', () => testCase(i), {signal})
    b.addEventListener('keydown', (e) => {
      const delta = ({ArrowDown:17, ArrowUp:-17, ArrowLeft:-1, ArrowRight:1} as Record<string,number>)[e.key]
      if (!delta) return
      e.preventDefault(); e.stopPropagation()
      const j = clamp(i+delta,0,67)
      testCase(j)
      trials[j].focus()
    },{signal})
  })
  panel.addEventListener('click', (e) => {
    const data = (e.target as HTMLElement).closest('button')?.dataset
    if (!data) return
    if (data.nudge) pick(shift + Number(data.nudge), clock.tick)
    if (data.alignment) {
      const trial = good[Number(data.alignment)]
      pick(trial.z,CROSSING+trial.s)
    }
    if (data.phase || data.preset || data.short) {
      if (data.phase) phase = (phase + 396 + Number(data.phase))%396
      if (data.preset) {
        phase = Number(data.preset)
        shift = 0
        clock.tick = CROSSING
      }
      if (data.short) program = options[Number(data.short)]
      clock.playing = false
      rebuild()
    }
  }, {signal})
  phaseInput.addEventListener('input', () => {
    phase = Number(phaseInput.value)
    rebuild()
  },{signal})
  shiftInput.addEventListener('input', () => pick(Number(shiftInput.value),clock.tick), {signal})
  let drag: {x:number, y:number, dx:number, scale:number, t:number, id:number} | undefined
  canvas.addEventListener('pointerdown', e => {
    if (e.button !== 0) return
    const box = canvas.getBoundingClientRect()
    const at = layout.panels.find(p => e.clientX - box.left < p.left + p.width)
    tooltip.hidden = true
    drag = {x:e.clientX,y:e.clientY,dx:shift,scale:Math.max(4,at?.pitch || 4), t:clock.tick,id:e.pointerId}
    canvas.setPointerCapture(e.pointerId)
    clock.playing = false
  },{signal})
  function move(e:PointerEvent) {
    if (!drag || drag.id !== e.pointerId) return
    const dx = e.clientX - drag.x
    if (Math.abs(dx) > Math.abs(e.clientY - drag.y) && Math.abs(dx) > 2) {
      pick(drag.dx + Math.round(dx / drag.scale), drag.t)
    } else {
      pick(drag.dx, layout.tick(e.clientY - canvas.getBoundingClientRect().top))
    }
  }
  canvas.addEventListener('pointerleave',()=>{tooltip.hidden=true},{signal})
  canvas.addEventListener('pointermove',e => {
    if (drag) return move(e)
    if (e.pointerType !== 'mouse') return
    const rect = canvas.getBoundingClientRect()
    const x = e.clientX - rect.left, y = e.clientY - rect.top
    const n = layout.panels.findIndex(p=> x>=p.left && x<p.left+p.width)
    tooltip.hidden = n < 0 || y < layout.start || y >= layout.end
    if (tooltip.hidden) return
    const {pitch, left, cells} = layout.panels[n]
    const view = sample.views[n]
    const i = view.center - Math.floor(cells/2) + Math.floor((x-left)/pitch)
    const t = layout.tick(y)
    tooltip.textContent = `Step ${t}  ·  cell ${signed(view.origin+i)}  ·  ${view.read(i,t-CROSSING)}`
    tooltip.style.left = clamp(x + 6, 0, w-tooltip.offsetWidth) + 'px'
    tooltip.style.top = (y - 36) + 'px'
  },{signal})
  canvas.addEventListener('pointerup',e => {move(e); drag=undefined},{signal})
  canvas.addEventListener('lostpointercapture',() => {drag = undefined},{signal})
  canvas.addEventListener('keydown',e => {
    const key = e.key
    if (!key.startsWith('Arrow')) return
    e.preventDefault(); e.stopPropagation()
    pick(shift + Number(key === 'ArrowRight') - Number(key === 'ArrowLeft'),
      clock.tick + Number(key === 'ArrowDown') - Number(key === 'ArrowUp'))
  },{signal})

  function resize() {
    root.classList.toggle('tiny', root.clientHeight < 252)
    redraw()
  }
  rebuild()
  return {
    resize, frame:render,
    zoom(factor:number) {zoom = clamp(zoom*factor, .34, 1.15); redraw()},
    resetView() {
      zoom = 1; shift = 0; phase = 98; program = options[1]
      clock.playing = false; clock.tick = CROSSING; rebuild()
    },
  }
}
