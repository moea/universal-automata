import {ether, TARGET, type Flight, type Program} from './flight'

export const CROSSING = 32
export const LAST = 2 * CROSSING
export const mint = '#84f7d4', ivory = '#faf5e6', amber = '#ffb762', muted = '#9babb9'
export const fmt = (x: number) => x.toLocaleString('en-US').replace('-', '−')
export const signed = (x: number) => (x > 0 ? '+' : '') + fmt(x)
export const clamp = (x: number, min: number, max: number) => Math.min(max, Math.max(min, x))
export const mono = '"IBM Plex Mono", ui-monospace, monospace'
export const sans = '"Inter Variable", system-ui, sans-serif'
export type Pen = CanvasRenderingContext2D
export function setup(c: HTMLCanvasElement, w: number, h: number) {
  const dpr = Math.min(window.devicePixelRatio || 1, 2.5)
  const width = Math.round(w * dpr), height = Math.round(h * dpr)
  if (c.width !== width) c.width = width
  if (c.height !== height) c.height = height
  const pen = c.getContext('2d')!
  pen.setTransform(width / w, 0, 0, height / h, 0, 0)
  pen.clearRect(0, 0, w, h)
  return pen
}

function stroke(c: Pen, x: number, y: number, x2: number, y2: number, color: string) {
  c.beginPath()
  c.moveTo(x, y); c.lineTo(x2, y2)
  c.strokeStyle = color
  c.stroke()
}

export function diagramLayout(w: number, h: number, zoom: number) {
  const compact = w < 640
  const margin = compact ? 21 : 38
  const gap = compact ? 9 : 22
  const start = h < 210 ? 23 : compact ? 35 : 48
  const bottom = h < 235 ? 5 : compact ? 19 : 29
  const rows = LAST + 1
  const heights = (h - start - bottom) / rows
  const total = w - margin - 3 * gap - 2
  const widths = [0.203, 0.333, 0.232, 0.232]
  let left = margin
  const panels = widths.map((f,i) => {
    const width = f * total
    const cells = Math.ceil([44, 74, 52, 52][i] / zoom)
    const panel = {left, width, cells, pitch: width / cells}
    left += width + gap
    return panel
  })
  const y = (t: number) => start + (t + 0.5) * heights
  const tick = (pos: number) => clamp(Math.floor((pos-start)/heights), 0, LAST)
  return {panels, start, bottom, heights, end: h - bottom, compact, margin, y, tick}
}

export type Bounds = ReturnType<typeof diagramLayout>
export interface ViewState { flight: Flight, program: Program, tick: number, shift: number }

// The four panels share a time axis. Horizontal gaps are omitted, never
// simulated as neighbours. The microstructure is the actual Rule 54 raster.
export function drawBackground(c: Pen, area: Bounds, state: ViewState) {
  const {panels,start,end,compact,heights,margin,y} = area
  const {flight} = state
  c.font = `${compact ? 9 : 10}px ${mono}`
  c.textAlign = 'right'
  c.textBaseline = 'middle'
  for (let t = 0; t <= LAST; t += heights < 3 ? 16 : 8) {
    c.fillStyle = muted
    c.fillText(String(t), margin - 8, y(t))
  }
  for (let n = 0; n < 4; n++) {
    const {left,width,pitch,cells} = panels[n]
    const view = flight.views[n]
    const x0 = view.center - Math.floor(cells / 2)
    const accent = n < 2 ? mint : ivory
    if (n) {
      const x = (panels[n-1].left + panels[n-1].width + left) / 2
      for (const v of [start, end]) {
        for (const d of [-1.6,1.6]) stroke(c,x+d-1.3,v+2.5,x+d+1.3,v-2.5,'#6c7d8a')
      }
    }
    c.fillStyle = '#080f16'
    c.fillRect(left, start, width, end-start)
    // Distinguish the periodic ether from the hardware and the moving packet.
    // A quiet live cell stays visible as a low-intensity lattice point.
    const colors = n < 2 ? ['#101f28','#25404a','#123e3c','#8aefca']
                          : ['#101f28','#25404a','#474031','#faeac5']
    const insetX = Math.min(.54, pitch * .093)
    const insetY = Math.min(.54, heights * .093)
    for (let t = 0; t <= LAST; t++) {
      const tau = t - CROSSING
      const py = start + t * heights
      for (let j = 0; j < cells; j++) {
        const x = x0 + j
        const bit = view.read(x, tau)
        const active = bit !== ether(x, tau)
        c.fillStyle = colors[bit + (active ? 2 : 0)]
        c.fillRect(left + j*pitch + insetX, py + insetY, pitch-2*insetX, heights-2*insetY)
      }
    }
    c.strokeStyle = '#788e983d'
    c.strokeRect(left,start,width,end-start)
    c.font = `500 ${compact ? 10 : 13}px ${sans}`
    c.textAlign = 'left'
    c.fillStyle = accent
    const label = compact ? ['Marker','Station','Lead','Tail'][n] : view.name
    c.fillText(label, left, start - (start > 41 ? 32 : 13), width - (compact ? 16 : 39))
    if (start > 41) {
      c.fillStyle = muted
      c.font = `10.5px ${mono}`
      const text = n === 0 ? signed(state.program.offsets[0]) :
        n === 1 ? '0  ·  +12  ·  +43' : signed(view.origin)
      c.fillText(text, left, start - 13, width - 3)
    }
  }
}

export function drawSample(c: Pen, w: number, h: number, area: Bounds, state: ViewState) {
  const {flight,program,tick,shift} = state
  const {panels, start, end, y, compact, margin} = area
  const at = y(tick)
  const bits = flight.bits(shift, tick - CROSSING)
  c.save()
  c.textBaseline = 'middle'
  c.fillStyle = mint
  c.fillRect(0, at - 8, margin - 3, 16)
  c.textAlign = 'center'
  c.font = `600 ${compact ? 9 : 11}px ${mono}`
  c.fillStyle = '#091616'
  c.fillText(String(tick), (margin - 3)/2, at)
  stroke(c, margin - 3, at, w, at, '#b7e7dc80')
  for (let n = 0; n < 4; n++) {
    const {left, width, cells, pitch} = panels[n]
    const view = flight.views[n]
    const x0 = view.center - Math.floor(cells / 2)
    const bx = left + width
    const fontSize = compact ? 10 : 14
    for (let k = view.first; k < view.last; k++) {
      const local = program.offsets[k] - view.origin + shift
      const x = left + (local - x0 + 0.5)*pitch
      const match = bits[k] === TARGET[k]
      const color = match ? mint : amber
      c.textAlign = 'right'
      c.font = `500 ${fontSize}px ${mono}`
      c.fillStyle = color
      c.fillText(bits[k], bx - (view.last-k-1)*(compact ? 6 : 11), start - (start > 41 ? 32 : 13))
      c.setLineDash([2, 4])
      stroke(c, x, start, x, end, match ? '#9bffe397' : '#ffb45dbb')
      c.setLineDash([])
      const r = Math.min(pitch * 1.55, compact ? 3.2 : 6.25)
      c.fillStyle = color
      c.beginPath()
      c.moveTo(x-3,start); c.lineTo(x+3,start); c.lineTo(x,start+4)
      c.fill()
      c.shadowColor = color
      c.shadowBlur = 11
      c.strokeStyle = color
      c.lineWidth = compact ? 1.3 : 2
      c.beginPath(); c.arc(x, at, r, 0, Math.PI*2)
      c.fillStyle = '#071112'
      c.fill(); c.stroke()
      c.shadowBlur = 0
      c.lineWidth = 1
      if (bits[k] === '1') {
        c.fillStyle = color
        c.beginPath(); c.arc(x, at, r*.57, 0, Math.PI*2); c.fill()
      }
    }
  }
  c.restore()
  if (area.bottom > 9) {
    c.textBaseline = 'middle'
    c.textAlign = 'left'
    c.font = `${compact ? 9 : 10.5}px ${mono}`
    c.fillStyle = muted
    c.fillText(compact ? '↓ steps   // gaps omitted' : '↓ elementary steps     // gaps omitted     ·     offsets in cells', margin, h - 7, w*.67)
    c.textAlign = 'right'
    c.fillText(compact ? '← west' : '← train motion', w-2, h-7)
  }
}
