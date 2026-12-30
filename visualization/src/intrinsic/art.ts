// The engraved, time-independent layer of each model. Positions below use
// percentages of the side. The changing bits are drawn separately in 3D.
import * as THREE from 'three'
import type { WaveRun, OperationRun } from './model'

type Pen = CanvasRenderingContext2D
export const cold = '#73edff', warm = '#ffe5a2', violet = '#a9adff'

function canvas(size: number) {
  const element = document.createElement('canvas')
  element.width = size
  element.height = size
  const ctx = element.getContext('2d')!
  ctx.scale(size / 100, size / 100)
  const texture = new THREE.CanvasTexture(element)
  texture.colorSpace = THREE.SRGBColorSpace
  texture.anisotropy = 2
  return {ctx, texture}
}

function stroke(p: Pen, x: number, y: number, X: number, Y: number, color: string, w: number) {
  p.strokeStyle = color
  p.lineWidth = w
  p.beginPath()
  p.moveTo(x, y)
  p.lineTo(X, Y)
  p.stroke()
}
function text(p: Pen, str: string, x: number, y: number, size: number, color: string, center = false) {
  p.textAlign = center ? 'center' : 'left'
  p.textBaseline = 'middle'
  p.font = '600 ' + size + 'px "IBM Plex Mono", monospace'
  p.fillStyle = color
  p.fillText(str, x, y)
}

function ground(n: number) {
  const {ctx:p, texture} = canvas(n === 100 ? 1536 : 1024)
  const wash = p.createLinearGradient(100, 0, 0, 100)
  wash.addColorStop(0,'#253a77')
  wash.addColorStop(.48,'#111e3c')
  wash.addColorStop(1,'#182b56')
  p.fillStyle = wash
  p.fillRect(0,0,100,100)
  const g = p.createRadialGradient(34, 68, 5, 34, 68, 83)
  g.addColorStop(0,'#111f3e22')
  g.addColorStop(1,'#03081877')
  p.fillStyle = g
  p.fillRect(0,0,100,100)
  p.lineCap = 'round'
  const pitch = 100 / n
  if (n <= 180) for (let i = 1; i < n; i++) {
    const v = pitch * i
    const c = i % 10 === 0 ? '#5677ac66' : '#6e87c328'
    stroke(p,v,0,v,100,c,.078)
    stroke(p,0,v,100,v,c,.078)
  }
  if (n === 100) {
    p.fillStyle = '#849cef8a'
    for (let y = .5; y < 100; y++) for (let x = .5; x < 100; x++) p.fillRect(x-.071,y-.071,.142,.142)
  }
  p.strokeStyle = '#738cce'
  p.lineWidth = .16
  p.strokeRect(.08,.08,99.84,99.84)
  return {p, texture}
}

export function plainBoard(n: number) { return ground(n).texture }

// All legal signal routes in the binary instance, in the coordinates of Supplementary Appendix B.1.
export function waveBoard(w: WaveRun, routes: boolean) {
  const {p, texture} = ground(100)
  function track(x: number, y: number, X: number, Y: number) {
    const dx = Math.sign(X-x), dy = Math.sign(Y-y)
    x += .5; y += .5; X += .5; Y += .5
    stroke(p,x,y,X,Y,'#080f24',.65)
    stroke(p,x,y,X,Y,'#496ab4',.26)
    stroke(p,x,y,X,Y,'#778acb',.075)
    for (let t = 3; t < Math.abs(X-x) + Math.abs(Y-y) - 1; t += 8) {
      const a = x + dx*t, b = y + dy*t
      for (const m of [-.28, .28]) stroke(p,a,b,a - dx*.4 + dy*m, b - dy*.4 + dx*m,'#91a2ec',.12)
    }
  }
  const a = 72, b = 57
  p.fillStyle = '#122337'
  p.fillRect(1.5,71.5,37,16)
  p.fillStyle = '#292840'
  p.fillRect(4.5,56.5,54,15)
  for (let v = 0; v < 2; v++) {
    const Z = 7 - 2*v, O = 8 + 2*v, D = 14 + 2*v, N = 18 + 2*v
    const E = 53 - 2*v, S = 57 - 2*v, W = 2 + 2*v, store = 52 + v*2
    const west = 95 - 2*v, south = 96 + 2*v, own = 2 + 2*v
    track(Z,71,Z,own); track(Z,own,O,own); track(O,own,O,88)
    track(-1,store,W,store); track(W,store,W,88)
    track(Z,store,100,store); track(D,store,D,south)
    track(D,west,-1,west); track(D,south,N,south)
    track(N,south,N,100); track(N,-1,N,88)
    track(100,west,E,west); track(E,west,E,56)
    track(S,store,S,-1); track(S,100,S,store)
  }
  for (let k = 0; k < 8; k++) {
    const T = 37 - 2*k
    track(T, a + 2*k, T, 56)
    track(2 + (k & 2), a + 2*k, T, a + 2*k)
    track(57 - 2*(k >> 2), b + 2*k, 7 - 2*(k & 1), b + 2*k)
  }
  if (routes) {
    const drawn = new Uint8Array(10_000)
    for (let t = 0; t < 200; t++) {
      for (const i of w.history[t]) {
        const pair = w.frames[t][i], x = i%100, y = Math.floor(i/100)
        const line = (d: number, dx: number, dy: number) => {
          if (!(pair & d) || (drawn[i] & d)) return
          drawn[i] |= d
          const col = (dx || dy) < 0 ? warm : cold
          stroke(p,x+.5,y+.5,x+dx+.5,y+dy+.5,col + '31',.7)
          stroke(p,x+.5,y+.5,x+dx+.5,y+dy+.5,col + 'bb',.21)
        }
        line(1,y % 2 ? -1 : 1,0)
        line(2,0,x % 2 ? -1 : 1)
      }
    }
  }
  text(p, 'A   MATCH', 39.2, 79, 2.13, cold)
  text(p, 'B   FILTER', 62, 64, 2.35, warm)
  text(p, 'STORE', 83, 49.3, 1.95, '#a5c5ff')
  text(p, 'EAST   ←', 84, 89, 1.9, '#afbbe7')
  text(p, '↓ N', 21.5, 3.6, 1.8, cold)
  text(p, '↑ S', 59.8, 97, 1.8, warm)
  text(p, 'W →', 1.3, 49.3, 1.65, cold)
  return texture
}

export const table = {x: 63, y: 5, side: 34}
// Eight columns, r increasing from east to west as in the actual square.
export function filterBoard(w: WaveRun) {
  const {ctx:p, texture} = canvas(768)
  p.fillStyle = '#0a132b'
  p.fillRect(0,0,100,100)
  p.strokeStyle = '#6d81c2'
  p.lineWidth = .56
  p.strokeRect(.35,.35,99.3,99.3)
  text(p,'TABLE B',5,8,6.7,'#d5deff')
  text(p,'r = '+w.r,68,8,5.7,cold)
  p.fillStyle = '#9783554b'
  p.fillRect(4, 23+w.j*9, 92,9)
  p.fillStyle = '#4dc5ff35'
  p.fillRect(23+(7-w.r)*9, 14,9,81)
  for (let i=0; i<8; i++) {
    const pos = 27.5 + 9*i
    text(p,''+(7-i),pos,18.5,5.2,i===7-w.r ? cold : '#96a2c3',true)
    text(p,''+i,11,pos,5.2,i===w.j ? warm : '#96a2c3',true)
    for (let j=0; j<8; j++) {
      const y = 27.5 + 9*j
      const hit = i === 7-w.r && j === w.j
      if (hit) {
        p.fillStyle = warm
        p.beginPath(); p.arc(pos,y,3.7,0,Math.PI*2); p.fill()
      }
      if (w.kinds[23+2*i+100*(57+2*j)] === 0) {
        p.fillStyle = hit ? '#0b1d32' : '#88d6fd'
        p.beginPath(); p.arc(pos,y,1.52,0,Math.PI*2); p.fill()
      } else {
        for (const s of [-1,1]) stroke(p,pos-1.6,y-1.6*s,pos+1.6,y+1.6*s,'#8482bd',1.07)
      }
    }
  }
  return texture
}

export function operationBoard(o: OperationRun) {
  const {p, texture} = ground(13)
  const u = 100/13
  for(let line=0;line<13;line++){
    const pos = (line+.5)*u
    stroke(p,0,pos,100,pos, line===6 ? '#397a97' : '#324b85',.33)
    stroke(p,pos,0,pos,100, line===6 ? '#806750' : '#324b85',.33)
  }
  for (let i=0; i<169; i++) {
    const x = i%13, y = Math.floor(i/13)
    const px = (x+.5)*u, py=(y+.5)*u
    const dx = (o.origin.y + y) % 2 ? -1 : 1, dy = (o.origin.x + x) % 2 ? -1 : 1
    for(const k of [-1,1]){
      stroke(p,px+dx*3.69,py,px+dx*3.17,py+k*.39,'#819ad8',.18)
      stroke(p,px,py+dy*3.69,px+k*.39,py+dy*3.17,'#819ad8',.18)
    }
    if (o.gates[i]) {
      p.strokeStyle = '#96b9ff'; p.lineWidth = .14
      p.beginPath()
      p.moveTo(px,py-2.3);p.lineTo(px+2.3,py);p.lineTo(px,py+2.3);p.lineTo(px-2.3,py)
      p.closePath();p.stroke()
    } else {
      const horiz = dx!==dy
      stroke(p,px-(horiz?2.1:0),py-(horiz?0:2.1),px+(horiz?2.1:0),py+(horiz?0:2.1),'#829ac9',.35)
    }
  }
  return texture
}
