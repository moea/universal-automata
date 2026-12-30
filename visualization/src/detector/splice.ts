import type {Context} from '../scene'
import {toWolfram, fromWolfram} from '../numbering'
import {BAND_MAX, code, evolveBand, inBand, RADIUS, ROWS, sourceIndependent, type Host} from './band'
import {amber, clamp, fmt, ivory, mint, mono, muted, sans, setup} from './diagram'

const seedRadius = 8
export function splice(ctx:Context, root: HTMLElement, panel: HTMLElement, signal: AbortSignal) {
  root.classList.remove('tiny')
  const {clock} = ctx
  Object.assign(clock,{unit:'Step', max:BAND_MAX, tick:1, playing:false, hz:3, loop:true})
  ctx.hint('Flip a source bit or drag either boundary to move the five-row band')
  root.innerHTML = `<div class="r54-seed">
        <div class="row"><span class="label">Input row</span>
           <span class="r54-status" aria-live="polite"></span></div>
        <div class="row r54-cells">${Array.from({length:2*seedRadius+1},(_,i) =>
          `<button data-bit="${i-seedRadius}" title="Toggle source bit ${i-seedRadius}">0</button>`).join('')}
        </div>
      </div>
      <div class="r54-plot r54-band"><canvas tabindex="0"
        aria-label="Compare the two evolutions. Drag a boundary or use up and down arrows to move the cut."></canvas></div>
      <div class="r54-footer">
        <div class="segments"><button data-example="2">Safe cut</button><button data-example="0">Broken cut</button></div>
        <span class="summary"></span>
      </div>`
  panel.innerHTML = `<div class="section">
    <div class="label">Planar rule</div>
    <div class="segments">${[2254,1841].map(toWolfram).map((n,i)=>`<button data-host="${n}">${n}${i?' · alternating':''}</button>`).join('')}</div>
    <div class="row"><span class="label">Cut below row</span><output class="value cut"></output></div>
    <input type="range" min="0" max="4" value="2" aria-label="Cut below row">
    <p class="integrity"></p>
  </div>
  <div class="section">
    <div class="label">Column codes at this step</div>
    <table class="r54-word">
      <thead><tr><th>Row</th><th colspan="2">Even x</th><th colspan="2">Odd x</th></tr>
      <tr><td>Bit</td><td>0</td><td>1</td><td>0</td><td>1</td></tr></thead>
      <tbody>${[0,1,2,3,4].map(y=>`<tr><th>${y}</th><td></td><td></td><td></td><td></td></tr>`).join('')}</tbody></table>
    <p>Compare bits 0 and 1 in the two rows beside the dashed line.</p>
  </div>
  <details class="panel-fold"><summary>How the cut works</summary>
    <p>Each input bit gives a column of five cells, repeated vertically. Keep one band and use the zero input outside it.</p>
    <div class="legend" style="--swatch:#84f7d4">Live cell inside the band</div>
    <div class="legend" style="--swatch:#7798ae">Live cell outside the band</div>
    <div class="legend" style="--swatch:#ffb762">The two outputs differ</div>
    <p>The first plane evolves after the cut. The second joins the input and zero planes after each evolves separately. If both boundary rows ignore the input at every step, each side still sees its expected neighbours.</p>
    <p>Coordinates are relative to the centre input bit. Unshown input bits are zero. Every visible cell is computed from its full backward cone.</p>
  </details>`
  const canvas = root.querySelector('canvas')!
  const cells = root.querySelectorAll<HTMLButtonElement>('[data-bit]')
  const status = root.querySelector<HTMLElement>('.r54-status')!
  const summary = root.querySelector<HTMLElement>('.summary')!
  const cutInput = panel.querySelector('input')!
  const tableRows = panel.querySelectorAll<HTMLTableRowElement>('tbody tr')
  const seed = new Set([0])
  let host: Host = ctx.rule===1841?1841:2254, cut = 2, zoom = 1, last = -1
  let planes = evolveBand(host,seed,cut)
  let geometry: {top:number, step:number, rows:number}[] = []

  function render() {
    if (clock.tick === last) return
    const t = clock.tick, w = canvas.clientWidth, h = canvas.clientHeight
    if (!w || !h) return
    last = t
    const c = setup(canvas,w,h)
    const stacked = w < 635 && h > 245
    const pad = 23
    const regionWidth = (w - (stacked ? 0 : 27))/(stacked ? 1 : 2)
    const regionHeight = stacked ? (h-11)/2 : h
    const rows = regionHeight > 190 ? ROWS : 7
    const height = Math.max(1,regionHeight - 25)
    const step = height / (2*rows+1)
    const radius = clamp(Math.round((regionWidth-pad)/Math.max(4,step)/2/zoom),seedRadius+1,RADIUS)
    const dx = (regionWidth-pad-4)/(radius*2+1)
    const font = (small:boolean) => `${small ? 10 : 12}px ${mono}`
    let misses = 0, first = ''
    c.textBaseline = 'middle'
    const good = sourceIndependent(host,cut)
    const accent = good ? mint : amber
    geometry = []
    for (let side=0;side<2;side++) {
      const top = 20 + (stacked ? side*(regionHeight+11) : 0)
      const left = pad + (stacked ? 0 : side*(regionWidth+27))
      const right = left + dx*(2*radius+1)
      geometry.push({top,step,rows})
      c.textAlign = 'left'
      c.font = `500 ${regionWidth<260?10:13}px ${sans}`
      c.fillStyle = ivory
      c.fillText(side === 0 ? 'Cut, then evolve' : 'Evolve, then cut',left,top-13)
      if (regionWidth > 270) {
        c.font = font(true)
        c.textAlign = 'right'
        c.fillStyle = muted
        c.fillText(`${fmt(-radius)} ≤ x ≤ ${radius}`,right,top-13)
      }
      for(let y=-rows; y<=rows; y++) {
        const py = top + step*(y+rows)
        const inside = inBand(y,cut)
        const gap = Math.min(step,dx)*0.1
        if (step>=9 || y%2===0 && step>=5 || y===0) {
          c.font = font(true)
          c.textAlign = 'right'
          c.fillStyle = inside ? mint : muted
          c.fillText(fmt(y),left-6,py+step/2)
        }
        for (let x=-radius; x<=radius; x++) {
          const actual = planes.actual(x,y,t)
          const expected = planes.expected(x,y,t)
          const live = side === 0 ? actual : expected
          const mismatch = actual !== expected
          const px = left+(x+radius)*dx
          c.fillStyle = mismatch ? (live ? amber : '#643c20')
            : inside ? (live ? mint : '#163136') : (live ? '#557388' : '#121d28')
          c.fillRect(px+gap, py+gap, dx-2*gap, step-2*gap)
          if (mismatch) {
            if (side === 0 && misses++ === 0) first = `(${fmt(x)}, ${fmt(y)})`
            c.strokeStyle = amber
            c.lineWidth = 1.4
            c.strokeRect(px,py,dx,step)
            if (dx > 9 && step > 10) {
              c.fillStyle = live ? '#291506' : ivory
              c.font = font(true)
              c.textAlign = 'center'
              c.fillText(String(live),px+dx/2,py+step/2)
            }
          }
        }
      }
      for (const v of [cut-4,cut+1]) {
        const py = top + (v+rows)*step
        c.strokeStyle = accent
        c.setLineDash([4,4])
        c.lineWidth = 1.5
        c.beginPath(); c.moveTo(left,py); c.lineTo(right,py); c.stroke()
        c.setLineDash([])
        c.fillStyle = accent
        c.beginPath(); c.arc(right,py,3.5,0,Math.PI*2); c.fill()
      }
    }
    status.textContent = misses ? `${misses} difference${misses===1?'':'s'}` : 'Visible cells agree'
    status.classList.toggle('fail', Boolean(misses))
    summary.textContent = misses ? `First visible difference at ${first}.` :
      good ? `Rows ${fmt(cut-4)} to ${cut} fit the zero-input exterior.`
        : 'This seam carries input data. Agreement here is inconclusive.'
    tableRows.forEach((row,y) => {
      row.classList.toggle('seam',y === cut)
      row.classList.toggle('sensitive',!good)
      row.querySelectorAll('td').forEach((td,j) => {
        const b = code(host, Math.floor(j/2),y,t,j%2)
        td.textContent = String(b)
        td.classList.toggle('one',!!b)
      })
    })
  }
  function refresh() {
    ctx.share(host)
    cutInput.value = String(cut)
    cutInput.style.setProperty('--r54-progress', cut*25+'%')
    panel.querySelector('.cut')!.textContent = String(cut)
    const good = sourceIndependent(host,cut)
    panel.querySelector('.integrity')!.textContent = good
      ? `Rows ${cut} and ${(cut+1)%5} ignore the input. This cut works at every step.`
      : 'This cut crosses data. Try Broken cut to see a mismatch.'
    cells.forEach((b,i) => {
      const on = seed.has(i-seedRadius)
      b.textContent = on ? '1' : '0'
      b.classList.toggle('active',on)
      b.setAttribute('aria-pressed',String(on))
    })
    root.querySelectorAll<HTMLButtonElement>('[data-example]').forEach(b =>
      b.classList.toggle('active', cut === Number(b.dataset.example)))
    panel.querySelectorAll<HTMLButtonElement>('[data-host]').forEach(b =>
      b.classList.toggle('active',toWolfram(host) === Number(b.dataset.host)))
    last = -1
    render()
  }
  function compute() {
    clock.playing = false
    planes = evolveBand(host, seed, cut)
    refresh()
  }
  function setCut(n:number) {
    const next = clamp(n,0,4)
    if (cut === next) return
    cut = next
    compute()
  }
  function example(n:number) {
    seed.clear(); seed.add(0)
    cut = n
    clock.tick = 1
    compute()
  }
  root.addEventListener('click', e => {
    const data = (e.target as HTMLElement).closest('button')?.dataset
    if (data?.bit) {
      const bit = Number(data.bit)
      if (seed.has(bit)) seed.delete(bit)
      else seed.add(bit)
      compute()
    }
    if (data?.example) example(Number(data.example))
  },{signal})
  panel.addEventListener('click', e => {
    const n = fromWolfram(Number((e.target as HTMLElement).closest('button')?.dataset.host))
    if (n !== 2254 && n !== 1841) return
    host = n
    compute()
  },{signal})
  cutInput.addEventListener('input',()=>setCut(Number(cutInput.value)),{signal})
  let drag:{id:number,y:number,step:number,start:number}|undefined
  canvas.addEventListener('pointerdown',e=>{
    if (e.button || !geometry.length) return
    const y = e.clientY - canvas.getBoundingClientRect().top
    const g = geometry.find(a => y>=a.top && y<=a.top+a.step*(2*a.rows+1))
    if (!g) return
    drag = {id:e.pointerId, y:e.clientY, step:g.step, start:cut}
    canvas.setPointerCapture(e.pointerId)
  },{signal})
  canvas.addEventListener('pointermove',e=>{
    if (drag && e.pointerId === drag.id) setCut(drag.start+Math.round((e.clientY-drag.y)/drag.step))
  },{signal})
  canvas.addEventListener('lostpointercapture',()=>{ drag=undefined },{signal})
  canvas.addEventListener('keydown', e => {
    if (e.key !== 'ArrowUp' && e.key !== 'ArrowDown') return
    e.preventDefault()
    setCut(cut + (e.key === 'ArrowUp' ? -1 : 1))
  },{signal})
  refresh()
  return {
    resize() {last = -1; render()},
    frame:render,
    zoom(factor:number) {zoom=clamp(zoom*factor,.28,2); last = -1; render()},
    resetView() {zoom=1; host=2254; example(2)},
  }
}
