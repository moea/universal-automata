import type * as THREE from 'three'

export type Slug = 'machine'|'intrinsic'|'atlas'|'detector'|'transfer'
export interface Clock {
  // Playback is managed by the shell. Assign directly, including in event handlers.
  tick: number   // integer, starts at 0
  renderedTick?: number // actual frame while catching up to a large seek
  max: number    // last tick inclusive, slider end. Default 256.
  hz: number     // base ticks/second at 1x
  playing: boolean
  replay(): void // show frame zero, then advance at the current playback speed
  loop: boolean  // wraps to zero by default
  unit: string   // short label, e.g. 'Slot'
}
export interface Context {
  renderer: THREE.WebGLRenderer
  canvas: HTMLCanvasElement  // renderer.domElement, fills stage below header
  stage: HTMLElement  // overlaid layers go in 'overlay'
  overlay: HTMLElement // absolute inset:0 pointer-events:none, append HTML labels, extra canvas etc
  tools: HTMLElement // left below title. Flex row with wrapping, max-width 360px. Mode buttons, etc.
  panel: HTMLElement // right sidebar, 296px INCLUDING padding 18, children use .section/.row
  clock: Clock
  signal: AbortSignal // aborted on scene exit; register DOM listeners with this
  accent: string // '#......'
  hint: (text: string)=>void // short mouse instructions below timeline or above it
  // Scene boundaries use internal IDs. The shell converts URL parameters.
  navigate: (slug: Slug, rule?: number)=>void
  share: (rule?: number, host?: number)=>void // update the current link without restarting
  rule?: number
  host?: number // optional Universe host
}
export interface View {
  // Entire stage dimensions in CSS px. Suggested visual center cx,cy between controls, may be < w/2.
  resize(w: number,h: number,cx: number,cy: number): void
  frame(dt: number): void // seconds since last frame, called even when paused
  dispose(): void
  zoom?(factor:number):void // + and - in shell, factor 1.25 or 0.8
  resetView?():void // recenter button
}
// Default export in each folder index.ts: function mount(ctx: Context): View
