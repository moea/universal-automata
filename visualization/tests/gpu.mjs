// With bun start running, set BASE_URL to override Vite's default origin.
import {chromium} from 'playwright'
import {strict as assert} from 'node:assert'
const browser=await chromium.launch({args:['--enable-unsafe-swiftshader']})
try{
 const page=await browser.newPage()
 page.on('console',m=>{if(['error','warning'].includes(m.type()))console.log(m.text().slice(0,800))})
 page.on('pageerror',e=>console.log(e.message))
 await page.goto((process.env.BASE_URL??'http://127.0.0.1:5173')+'/mark.svg')
 const report=await page.evaluate(async()=>{
  const {Bank}=await import('/src/atlas/gpu.ts')
  const {pattern,evolve,pack}=await import('/src/atlas/engine.ts')
  const {toWolfram}=await import('/src/numbering.ts')
  const T=await import('/tests/renderer.ts')
  const renderer=new T.WebGLRenderer({canvas:document.createElementNS('http://www.w3.org/1999/xhtml','canvas')})
  let seed=pattern(4)
  const bank=new Bank(renderer,seed)
  const gl=renderer.getContext()
  const pixels=new Uint32Array(4096*64*4)
  const mismatches=[]
  let bad=0
  for(const tick of [1,3,2,24,26,22,25,48,27]){
   if(tick===27){
    seed=pattern(0)
    bank.reset(seed)
   }
   while(bank.tick!==tick)bank.seek(tick)
   if(bank.texture!==bank.target(tick).texture)throw new Error('Displayed the wrong target')
   renderer.setRenderTarget(bank.target(tick))
   gl.readPixels(0,0,64,4096,gl.RGBA_INTEGER,gl.UNSIGNED_INT,pixels)
   renderer.setRenderTarget(null)
   let a=new Uint8Array(4096),b=a.slice()
   // Full coverage on early ticks. Sample across the texture for larger seeks.
   for(let n=0;n<4096;n+=tick<=3?1:13){
    a.set(seed)
    for(let t=0;t<tick;t++){evolve(n,a,b);[a,b]=[b,a]}
    const expected=pack(a)
    for(let j=0;j<128;j++){
     const i=4*((n&4032)*64+(j>>1)*64+(n&63))+(j&1)
     if(expected[j]!==pixels[i]){
      if(mismatches.length<5)mismatches.push([tick,toWolfram(n),j,expected[j],pixels[i]])
      bad++
     }
    }
   }
  }
  bank.dispose();renderer.dispose()
  return {bad,mismatches,error:gl.getError()}
 })
 console.log(report)
 assert.equal(report.error,0)
 assert.equal(report.bad,0)
}finally{await browser.close()}
