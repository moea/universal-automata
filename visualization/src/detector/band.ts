// Planar census §4, rule 2142 and the alternating version in 1953.
// Simulate all three planes independently. Each frame discards a one-cell
// margin, so no artificial boundary condition can affect the viewport.
import {mod} from './flight'
export type Host = 2254 | 1841
export const BAND_MAX = 24
export const RADIUS = 54
export const ROWS = 10
export function code(host: Host, x: number, y: number, t: number, a: number) {
  const even = mod(x + (host === 1841 ? t : 0), 2) === 0
  const i = mod(y, 5)
  if (i < 2) return even ? 1 - a : a
  return even ? Number(i === 3) : Number(i !== 3)
}

export function inBand(y: number, cut: number) { return y <= cut && y > cut-5 }

// Is either row straddling the seam capable of carrying input data?
export function sourceIndependent(host: Host, cut: number) {
  for (const x of [0,1]) for (const t of [0,1]) for (const y of [cut,cut+1]) {
    if (code(host, x,y,t,0) !== code(host, x,y,t,1)) return false
  }
  return true
}

function cross(host: Host, a: Uint8Array, i: number, width: number) {
  const k = a[i-1] + a[i+1] + a[i-width] + a[i+width]
  const opposite = k === 2 && a[i-width] === a[i+width]
  const offset = 6*a[i] + k + Number(k > 2 || opposite)
  return (host >> offset) & 1
}

export function evolveBand(host: Host, seed: ReadonlySet<number>, cut: number) {
  const rx = RADIUS + BAND_MAX
  const ry = ROWS + BAND_MAX
  const width = 2*rx+1, count = width*(2*ry+1)
  function idx(x:number,y:number) {return x + rx + width*(y+ry)}
  function plane(kind: 'on'|'off'|'cut') {
    const start = new Uint8Array(count)
    for (let y=-ry;y<=ry;y++) {
      const input = kind === 'on' || (kind === 'cut' && inBand(y,cut))
      for (let x=-rx;x<=rx;x++) start[idx(x,y)] = code(host,x,y,0,Number(input && seed.has(x)))
    }
    const frames = [start]
    for (let t=1;t<=BAND_MAX;t++) {
      const old = frames[t-1], a = new Uint8Array(count)
      for (let y=t-ry;y<=ry-t;y++) for (let i=idx(t-rx,y);i<=idx(rx-t,y);i++) {
        a[i] = cross(host,old,i,width)
      }
      frames.push(a)
    }
    return (x:number,y:number,t:number) => frames[t][idx(x,y)]
  }
  const input = plane('on'), zero = plane('off'), actual = plane('cut')
  const expected = (x:number,y:number,t:number) => (inBand(y,cut) ? input : zero)(x,y,t)
  return {input,zero,actual,expected}
}
