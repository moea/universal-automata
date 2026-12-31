import {defineConfig} from 'vite'
import {readFileSync} from 'node:fs'
// Include each supplement and note alongside its article in the static build.
const papers = [
  'papers/finite-start/finite-start.pdf',
  'papers/finite-start/supplement.pdf',
  'papers/intrinsic/intrinsic.pdf',
  'papers/intrinsic/optimisations.pdf',
  'papers/rule54/rule54.pdf',
  'papers/rule54/supplement.pdf',
  'papers/census/census.pdf',
  'papers/census/supplement.pdf',
  'papers/census/rule110.pdf',
  'papers/census/clock.pdf'
]
const bundled = ['three','lucide','@fontsource-variable/inter','@fontsource/ibm-plex-mono']
export default defineConfig({
  base:'./',
  server: {open:false, host:'127.0.0.1'},
  build:{rollupOptions:{output:{
    manualChunks(id){
      if(id.endsWith('/three.core.js'))return 'three-core'
      if(id.endsWith('/three.module.js'))return 'three-renderer'
    }
  }}},
  plugins:[{
    name:'papers',
    configureServer(server) {
      server.middlewares.use((req,res,next)=>{
        const file=req.url?.slice(1).split('?')[0]
        if(!file || !papers.includes(file))return next()
        res.setHeader('Content-Type','application/pdf')
        res.end(readFileSync('../'+file))
      })
    },
    generateBundle() {
      papers.forEach(fileName=>this.emitFile({type:'asset',fileName,source:readFileSync('../'+fileName)}))
      const notices=bundled.map(name=>name+'\n\n'+readFileSync('node_modules/'+name+'/LICENSE','utf8'))
      this.emitFile({type:'asset',fileName:'third-party-notices.txt',source:notices.join('\n\n')})
      this.emitFile({type:'asset',fileName:'.nojekyll',source:''})
    }
  }]
})
