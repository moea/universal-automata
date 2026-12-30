import raw from './codes.json'
import {exchange, transition} from '../atlas/engine'
import {toWolfram} from '../numbering'

// The horizontal input is a period on the infinite line. A multiple of four
// also closes the longest position-dependent code in the catalogue.
export const PERIOD = 24
export const LIMIT = 160
export const groups = ['Columns','Windows','Staggered','Pairs','Spacers']
export type Bits = Uint8Array
type Code = typeof raw[number]

function makeHost(code:Code, representative:number, reversed:boolean) {
  const g = code.g, width = PERIOD*g, h = code.phases[0][0].length
  const rule = reversed ? exchange(representative) : representative
  const flip = Number(reversed)
  const reads = code.phases.map(cols => {
    const taps = []
    for(let x=0;x<cols.length;x+=g) {
      const y = cols[x].findIndex(mask => mask === 204 || mask === 51)
      if (y === -1) throw Error('Unreadable column for rule '+toWolfram(rule))
      taps.push({y, invert:Number(cols[x][y] === 51) ^ flip})
    }
    return taps
  })
  return {code, representative, rule, width, h, g, reads, flip}
}

export type Host = ReturnType<typeof makeHost>
export function catalogue(reversed = false):Host[] {
  return raw.flatMap(code=>code.ids.map(id=>makeHost(code,id,reversed)))
    .sort((a,b)=>toWolfram(a.rule)-toWolfram(b.rule))
}
export function encode(host:Host, source:Bits, t:number) {
  const {width,h,g,flip} = host
  const cols = host.code.phases[t%2]
  const out = new Uint8Array(width*h)
  for(let x=0;x<width;x++) {
    const i = Math.floor(x/g)
    const triple = 4*source[(i+PERIOD-1)%PERIOD]+2*source[i]+source[(i+1)%PERIOD]
    const masks = cols[x%cols.length]
    for(let y=0;y<h;y++) out[y*width+x] = (masks[y]>>triple & 1)^flip
  }
  return out
}

export function decode(host:Host, grid:Bits, t:number) {
  const tap = host.reads[t%2]
  const out = new Uint8Array(PERIOD)
  for(let i=0;i<PERIOD;i++) {
    const {y,invert} = tap[i%tap.length]
    out[i] = grid[y*host.width+i*host.g]^invert
  }
  return out
}

export function elementary(source:Bits) {
  return source.map((m,i)=> m ^ (source[(i+PERIOD-1)%PERIOD] | source[(i+1)%PERIOD]))
}

export function step(host:Host, grid:Bits) {
  const {width,h,rule} = host
  const out = new Uint8Array(grid.length)
  for(let y=0;y<h;y++) {
    const row = y*width
    const north = (y+h-1)%h * width, south = (y+1)%h * width
    for(let x=0;x<width;x++) {
      out[row+x] = transition(rule,grid[row+x],grid[north+x],
        grid[row+(x+1)%width],grid[south+x],grid[row+(x+width-1)%width])
    }
  }
  return out
}

// The only use of the source beyond generation zero is as an independent
// check. Seeking backwards reuses actual cached physical frames.
export class Orbit {
  source:Bits[]
  grids:Bits[][]
  hosts:Host[]
  constructor(hosts:Host[],seed:Bits) {
    this.hosts=hosts
    this.source=[seed.slice()]
    this.grids=[hosts.map(h=>encode(h,seed,0))]
  }
  at(t:number) {
    while(this.grids.length<=t) {
      const j=this.grids.length-1
      this.source.push(elementary(this.source[j]))
      this.grids.push(this.hosts.map((host,i)=>{
        const a = step(host,this.grids[j][i])
        return host.g === 2 ? step(host,a) : a
      }))
    }
    return this.grids[t]
  }
}
export const equal = (a:Bits,b:Bits)=>a.length===b.length && a.every((v,i)=>v===b[i])
