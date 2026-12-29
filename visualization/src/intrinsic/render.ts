import * as THREE from 'three'
import type { Site, WaveRun, OperationRun } from './model'
import { background, type Film } from './host'
import { cold, warm, waveBoard, operationBoard, plainBoard, filterBoard, table } from './art'

type Data = WaveRun | OperationRun | Film
const clamp = THREE.MathUtils.clamp
const matrix = new THREE.Matrix4()
const color = new THREE.Color()
function clear(group: THREE.Group) {
  const resources = new Set<THREE.BufferGeometry | THREE.Material | THREE.Texture>()
  group.traverse(o => {
    if (o instanceof THREE.Mesh || o instanceof THREE.Points) {
      resources.add(o.geometry)
      const m = o.material as THREE.MeshBasicMaterial
      resources.add(m)
      if (m.map) resources.add(m.map)
      if (o instanceof THREE.InstancedMesh) o.dispose()
    }
  })
  for (const r of resources) r.dispose()
  group.clear()
}
function slab(parent: THREE.Group, width: number, height: number, depth: number, z: number, tint: string) {
  const mesh = new THREE.Mesh(new THREE.BoxGeometry(width,height,depth),
    new THREE.MeshLambertMaterial({color:tint}))
  mesh.position.z = z
  parent.add(mesh)
  return mesh
}
function decal(parent: THREE.Group, texture: THREE.Texture, size = 100, x = 0, y = 0, z = 0) {
  const plane = new THREE.Mesh(new THREE.PlaneGeometry(size,size),new THREE.MeshBasicMaterial({map:texture}))
  plane.position.set(x,y,z)
  parent.add(plane)
  return plane
}

class ArrayMesh {
  readonly mesh: THREE.InstancedMesh
  constructor(group: THREE.Group, count: number, glow = false, round = false) {
    const geo = round ? new THREE.SphereGeometry(.5,14,9) : new THREE.BoxGeometry()
    const material = glow ? new THREE.MeshBasicMaterial() : new THREE.MeshLambertMaterial()
    this.mesh = new THREE.InstancedMesh(geo, material, count)
    this.mesh.frustumCulled = false
    this.mesh.count = 0
    group.add(this.mesh)
  }
  put(x: number, y: number, z: number, dx: number, dy: number, dz: number, tint: string, angle = 0) {
    const i = this.mesh.count++
    if (angle) matrix.makeRotationZ(angle).scale(new THREE.Vector3(dx,dy,dz))
    else matrix.makeScale(dx,dy,dz)
    matrix.setPosition(x,y,z)
    this.mesh.setMatrixAt(i,matrix)
    this.mesh.setColorAt(i,color.set(tint))
  }
  commit() {
    this.mesh.instanceMatrix.needsUpdate = true
    if (this.mesh.instanceColor) this.mesh.instanceColor.needsUpdate = true
  }
}

// A single additive billboard pass for the luminous beads and their trails.
class Halos {
  readonly points: THREE.Points
  private readonly pos = new THREE.BufferAttribute(new Float32Array(3*6000), 3)
  private readonly colors = new THREE.BufferAttribute(new Float32Array(3*6000), 3)
  length = 0
  constructor(g: THREE.Group) {
    const c = document.createElement('canvas')
    c.width = c.height = 64
    const p = c.getContext('2d')!
    const grad = p.createRadialGradient(32,32,0,32,32,32)
    grad.addColorStop(0,'#fffffffa'); grad.addColorStop(.3,'#ffffff69'); grad.addColorStop(1,'#ffffff00')
    p.fillStyle = grad
    p.fillRect(0,0,64,64)
    const geo = new THREE.BufferGeometry()
    geo.setAttribute('position', this.pos); geo.setAttribute('color',this.colors)
    this.points = new THREE.Points(geo,new THREE.PointsMaterial({
      vertexColors:true, map:new THREE.CanvasTexture(c), sizeAttenuation:false, blending:THREE.AdditiveBlending,
      transparent:true, depthWrite:false, depthTest:false, opacity:.83
    }))
    this.points.frustumCulled = false
    this.points.renderOrder = 2
    g.add(this.points)
  }
  add(x: number,y: number,z: number,tint: string, intensity: number) {
    if (this.length >= this.pos.count) return
    const c = color.set(tint).multiplyScalar(intensity)
    this.pos.setXYZ(this.length,x,y,z)
    this.colors.setXYZ(this.length++,c.r,c.g,c.b)
  }
  commit() {
    this.pos.needsUpdate = this.colors.needsUpdate = true
    this.points.geometry.setDrawRange(0,this.length)
  }
}

export class Microscope {
  readonly scene = new THREE.Scene()
  private readonly camera = new THREE.OrthographicCamera(-1,1,1,-1,.1,1500)
  private readonly root = new THREE.Group()
  private readonly base = new THREE.Group()
  private readonly layer = new THREE.Group()
  private readonly cursor = new THREE.Group()
  private readonly hover = new THREE.Group()
  private readonly pulse = new ArrayMesh(this.root,6000,true)
  private readonly beads = new ArrayMesh(this.root,700,true,true)
  private readonly halos = new Halos(this.root)
  private readonly trail = new ArrayMesh(this.root,4800)
  private readonly ray = new THREE.Raycaster()
  private readonly projected = new THREE.Vector3()
  private readonly offset = new THREE.Vector2()
  private panel?: THREE.Mesh
  private hostTiles?: ArrayMesh
  private original = new Uint8Array()
  private raw?: THREE.DataTexture
  private rawPlane?: THREE.Mesh
  private width = 1440
  private height = 1
  private cx = .5
  private cy = .5
  private pixels = 1
  private angle = .28
  private tilt = .59
  private scale = 1
  private px = 0
  private py = 0
  private data!: Data
  labels = true

  constructor(private renderer: THREE.WebGLRenderer) {
    this.camera.position.z = 650
    this.root.add(this.base, this.layer, this.cursor, this.hover)
    this.scene.add(this.root)
    this.scene.add(new THREE.AmbientLight('#e4eeff',1.03))
    const light = new THREE.DirectionalLight('#fff8ed',2.8)
    light.position.set(-25,60,110)
    const side = new THREE.DirectionalLight('#839bff',2.4)
    side.position.set(80,-50,30)
    this.scene.add(light,side)
    // Deep blue layered edge with a very thin transparent-looking rim.
    slab(this.base,100.5,100.5,2.25,-1.58,'#142147')
    slab(this.base,100.66,100.66,.13,-2.47,'#4964a7')
    slab(this.base,100.66,100.66,.08,-.57,'#607bbb')
    slab(this.base,100,100,.48,-.28,'#334978')
    for (const g of [this.cursor,this.hover]) {
      const m = new THREE.MeshBasicMaterial({color:g===this.cursor ? '#fff5c8' : '#deebff',
        transparent:true, opacity:g===this.cursor ? 1 : .8, depthTest:false, depthWrite:false})
      const shape = new THREE.BoxGeometry()
      for (const a of [-1,1]) for (const b of [-1,1]) for (const v of [0,1]) {
        const arm = new THREE.Mesh(shape,m)
        arm.position.set(a*(v ? .5 : .35),b*(v ? .35 : .5),0)
        arm.scale.set(v ? .06 : .35, v ? .35 : .06, .01)
        arm.renderOrder = 5
        g.add(arm)
      }
      g.visible = false
    }
  }
  resize(w: number,h: number,cx: number,cy: number) {
    this.width=w; this.height=h
    this.cx=cx + (w>900 ? Math.min(60,cx*.116) : 0)
    this.cy=cy + (w>690 ? -5 : 5)
    this.transform()
  }
  private transform() {
    const hMargin = this.width < 690 ? 248 : this.width < 1000 ? 202 : 180
    const fit = Math.min((2*this.cx - (this.width>900 ? 179 : 66))/124,
      Math.max(160,this.height-hMargin)/107)
    this.pixels = Math.max(.8,fit)*this.scale
    const c = this.camera
    c.left = -this.cx / this.pixels
    c.right = (this.width-this.cx) / this.pixels
    c.top = this.cy / this.pixels
    c.bottom = (this.cy-this.height) / this.pixels
    c.updateProjectionMatrix()
    this.root.rotation.set(-this.tilt,0,this.angle,'XYZ')
    this.root.position.set(this.px/this.pixels,-this.py/this.pixels,0)
    this.root.updateMatrixWorld()
    c.updateMatrixWorld()
    const glow = !this.data || 'kinds' in this.data ? 5.1 : 'gates' in this.data ? 4.9 :
      Math.max(.83, 240 / this.data.width)
    ;(this.halos.points.material as THREE.PointsMaterial).size = Math.min(180,glow*this.pixels)
  }
  pose() {
    return { tilt:this.tilt, angle:this.angle, scale:this.scale, px:this.px, py:this.py }
  }
  restore(p: ReturnType<Microscope['pose']>) {
    Object.assign(this,p)
    this.transform()
  }
  center() {
    this.px = this.py = 0
    this.scale = 1
    this.transform()
  }
  home() {
    this.px = this.py = 0
    this.angle = this.width <= 690 ? .1 : .39
    this.tilt = .67
    this.scale = 1
    this.transform()
  }
  pan(dx: number, dy: number) {
    this.px += dx
    this.py += dy
    this.transform()
  }
  rotate(dx: number, dy: number) {
    this.angle += dx*.006
    this.tilt = clamp(this.tilt+dy*.006,0,1.27)
    this.transform()
  }
  flat() {
    this.tilt = this.angle = 0
    this.transform()
  }
  zoom(factor: number, x = this.cx, y = this.cy) {
    const next = clamp(this.scale*factor,.39,70)
    const k = next/this.scale
    this.px = (this.px + this.cx - x)*k + x - this.cx
    this.py = (this.py + this.cy - y)*k + y - this.cy
    this.scale = next
    this.transform()
  }
  hit(x: number, y: number): Site | null {
    this.offset.set(x/this.width*2-1,1-y/this.height*2)
    this.ray.setFromCamera(this.offset,this.camera)
    // Orthographic projection onto the top surface, independent of zoom.
    const point = this.projected.copy(this.ray.ray.origin).sub(this.root.position)
    const X = point.x, Y = point.y/Math.cos(this.tilt)
    const cs = Math.cos(this.angle), sn = Math.sin(this.angle)
    const u = 50 + X*cs + Y*sn, v = 50 - Y*cs + X*sn
    if (Math.min(u,v)<0 || Math.max(u,v)>=100) return null
    return {x:Math.floor(u*this.data.width/100),y:Math.floor(v*this.data.width/100)}
  }
  mark(site: Site | null, hover = false) {
    const cursor = hover ? this.hover : this.cursor
    cursor.visible = !!site
    if (!site) return
    const step = 100/this.data.width
    const scale = Math.max(step*1.05, (hover? 13:18)/this.pixels)
    cursor.position.set((site.x+.5)*step-50,50-(site.y+.5)*step,.22)
    cursor.scale.setScalar(scale)
  }

  set(data: Data, routes: boolean) {
    this.data = data
    clear(this.layer)
    this.hover.visible = false
    this.panel = this.rawPlane = undefined
    this.raw = undefined
    this.hostTiles = undefined
    const g = this.layer
    if ('kinds' in data) {
      decal(g,waveBoard(data,routes))
      const switches = new ArrayMesh(g,400)
      for (let i=0; i<10000; i++) {
        const k = data.kinds[i]
        if (!k) continue
        const x = i%100 - 49.5, y = 49.5 - Math.floor(i/100)
        const tint = k >= 11 ? '#9b88ff' : k >= 9 ? '#92b4ff' :
          k >= 7 ? '#6276a1' : k >= 5 ? '#ffcf8a' : '#57deec'
        switches.put(x,y,.32,1,1,.64,tint,k>=11 ? Math.PI/4 : 0)
        switches.put(x,y,.68,.56,.56,.09,k>=11 ? '#1e2449' : '#bdf6ff')
      }
      switches.commit()
      this.panel = decal(g,filterBoard(data),table.side,table.x+table.side/2-50,50-table.y-table.side/2,.1)
      this.panel.visible = this.labels
    } else if ('gates' in data) {
      decal(g,operationBoard(data))
      const markers = new ArrayMesh(g,400)
      const unit=100/13
      for (let i=0; i<169; i++) {
        const x = i%13, y = (i/13)|0
        const gate = data.gates[i], px=(x+.5)*unit-50, py=50-(y+.5)*unit
        const h = (x+y+data.origin.x+data.origin.y)%2
        markers.put(px,py,.48,gate ? 2.63 : h ? 3.3 : 1.25,gate ? 2.63 : h ? 1.25 : 3.3,
          gate ? .95 : .55, gate ? '#8384ff' : '#344677', gate ? Math.PI*.25 : 0)
        if (gate) markers.put(px,py,.995,1.33,1.33,.11,'#1a295d',Math.PI*.25)
      }
      markers.commit()
    } else {
      const w = data.width
      decal(g,plainBoard(w))
      this.original = new Uint8Array(w*w)
      for (const p of data.frames[0]) this.original[p] = 1
      this.hostTiles = new ArrayMesh(g,Math.max(...data.frames.map(f=>f.length))+1)
      this.raw = new THREE.DataTexture(new Uint8Array(w*w*4), w,w,THREE.RGBAFormat)
      this.raw.colorSpace = THREE.SRGBColorSpace
      this.raw.flipY = true
      this.rawPlane = decal(g,this.raw,100,0,0,.05)
      this.rawPlane.visible=false
    }
    this.transform()
  }

  filterVisible(on: boolean) {
    this.labels = on
    if(this.panel) this.panel.visible = on
  }
  draw(tick: number, trails: boolean, raw: boolean) {
    this.pulse.mesh.count = this.trail.mesh.count = this.beads.mesh.count = this.halos.length = 0
    const data = this.data
    if ('kinds' in data) {
      const tail = trails ? 13 : 0
      for (let ago=tail; ago>=0; ago--) {
        const t=tick-ago
        if (t<0) continue
        for (const p of data.history[t]) {
          const x = p%100 - 49.5, y = 49.5-Math.floor(p/100)
          const pair = data.frames[t][p]
          const returning = pair&1 ? Math.floor(p/100)&1 : p&1
          const tint = returning ? warm : cold
          if (ago) {
            const a = 1-ago/(tail+1)
            const col = returning ? (a>.55?'#e6b466':'#826746') : (a>.55?'#5ecbff':'#246b9d')
            this.trail.put(x,y,.78,.45+.43*a,.45+.43*a,.08,col)
            this.halos.add(x,y,.9,tint,.17*a*a)
          } else {
            this.halos.add(x,y,1.03,tint,.97)
            this.beads.put(x,y,1.05,1.6,1.6,1.6,'#ffffed')
            this.pulse.put(x,y,.65,1.08,1.08,1,tint,Math.PI/4)
          }
        }
      }
    } else if ('gates' in data) {
      const u=100/13
      for (let p=0; p<169; p++) {
        const x = p%13, y = Math.floor(p/13)
        const X=(x+.5)*u-50,Y=50-(y+.5)*u
        const H = (y+data.origin.y)%2 ? -1 : 1, V = (x+data.origin.x)%2 ? 1 : -1
        for (const mask of [1,2]) {
          const on = data.frames[tick][p]&mask
          const active = (data.frames[tick][p]^data.frames[0][p])&mask
          if (!on && !(active && trails)) continue
          const px = X+(mask===1 ? H*2.46 : 0), py=Y+(mask===2 ? V*2.46 : 0)
          const tint = on ? mask===1 ? cold : warm : '#ee9782'
          if (on) {
            this.beads.put(px,py,.86,1.37,1.37,1.37,tint)
            this.halos.add(px,py,1.1,tint,active && trails ? 1 : .4)
          }
          if (active && trails) this.pulse.put(px,py,.24,1.83,1.83,.23,tint,Math.PI/4)
        }
      }
    } else {
      const w = data.width, unit = 100/w
      const orig = this.original
      const mesh = this.hostTiles!
      const now = data.frames[tick]
      mesh.mesh.visible=!raw
      mesh.mesh.count=0
      this.rawPlane!.visible=raw
      if (raw) {
        const tex = this.raw!, base = background(data.rule,tick), rgba = tex.image.data
        for (let p=0; p<w*w; p++) {
          const bit = (base >> (((p%w)&1) + 2*(Math.floor(p/w)&1))) & 1
          rgba[p*4]=bit ? 189 : 11; rgba[p*4+1]=bit ? 235 : 18
          rgba[p*4+2]=bit ? 255 : 39; rgba[p*4+3]=255
        }
        for (const p of now) {
          const on = rgba[p*4]===11
          rgba[p*4]=on ? 189:11; rgba[p*4+1]=on ? 235:18; rgba[p*4+2]=on ? 255:39
        }
        tex.needsUpdate = true
      } else {
        const signal = new Set<number>()
        for (const p of now) {
          const x = (p%w+.5)*unit-50, y = 50-(Math.floor(p/w)+.5)*unit
          const changed = !orig[p]
          const h = unit * (changed ? .88 : .44)
          mesh.put(x,y,h/2+.01,unit*.93,unit*.93,h,changed ? cold : '#899bf2')
          if (changed) this.halos.add(x,y,h,cold,.66)
          if (trails) signal.add(p)
        }
        if (trails) {
          // A removal from a still wire is the signal in the ten wire hosts.
          for (const p of data.frames[0]) if (!signal.has(p)) {
            const x = (p%w+.5)*unit-50, y = 50-(Math.floor(p/w)+.5)*unit
            this.pulse.put(x,y,.095,unit*.7,unit*.7,.1,warm)
            this.halos.add(x,y,.28,warm,.5)
          }
        }
        mesh.commit()
      }
    }
    this.pulse.commit();this.beads.commit();this.trail.commit();this.halos.commit()
  }
  render() {this.renderer.render(this.scene,this.camera)}
  dispose() { clear(this.root) }
}
