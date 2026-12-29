import * as T from 'three'
import {fullVertex,soften,finish} from './material'
export class Glow {
 private base=new T.WebGLRenderTarget(1,1,{depthBuffer:true})
 private a=new T.WebGLRenderTarget(1,1,{depthBuffer:false})
 private b=this.a.clone()
 private quad:T.Mesh<T.PlaneGeometry,T.RawShaderMaterial>
 private scene=new T.Scene()
 private blur = this.pass(soften,{source:{value:null},stepUV:{value:new T.Vector2()},threshold:{value:1}})
 private final = this.pass(finish,{source:{value:this.base.texture},blurred:{value:this.b.texture},center:{value:new T.Vector2()}})
 private pass(fragmentShader:string, uniforms:Record<string,T.IUniform>){
  return new T.RawShaderMaterial({glslVersion:T.GLSL3, vertexShader:fullVertex,fragmentShader,uniforms,depthTest:false,depthWrite:false})
 }
 constructor(){
  this.quad=new T.Mesh(new T.PlaneGeometry(2,2),this.blur)
  this.quad.frustumCulled=false;this.scene.add(this.quad)
 }
 size(w:number,h:number,x:number,y:number){
  this.base.setSize(w,h)
  this.a.setSize(Math.ceil(w/4),Math.ceil(h/4))
  this.b.setSize(this.a.width,this.a.height)
  this.final.uniforms.center.value.set(x,1-y)
 }
 render(r:T.WebGLRenderer,scene:T.Scene,camera:T.Camera){
  r.setRenderTarget(this.base);r.render(scene,camera)
  this.quad.material=this.blur
  const u=this.blur.uniforms
  u.source.value=this.base.texture;u.stepUV.value.set(1/this.a.width,0);u.threshold.value=1
  r.setRenderTarget(this.a);r.render(this.scene,camera)
  u.source.value=this.a.texture;u.stepUV.value.set(0,1/this.a.height);u.threshold.value=0
  r.setRenderTarget(this.b);r.render(this.scene,camera)
  this.quad.material=this.final
  r.setRenderTarget(null);r.render(this.scene,camera)
 }
 dispose(){
  this.quad.geometry.dispose();this.base.dispose();this.a.dispose();this.b.dispose()
  this.blur.dispose();this.final.dispose()
 }
}
