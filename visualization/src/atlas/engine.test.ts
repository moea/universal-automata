import {expect, test} from 'bun:test'
import csv from '../../../lean/Rule54/aliases.csv?raw'
import {counts, masks, named, proofs, rules, pairs, pairKey} from './catalogue'
import {toWolfram} from '../numbering'
import {
  bounded, evolve, exchange, gray, metrics, notation, pack, pattern, seeds,
  transition, ungray, wordStep,
} from './engine'

// Truth-table index for the 16 neighbour masks in N,E,S,W bit order.
// Masks 0101 and 1010 are opposite pairs (class 3).
const classes = [0,1,1,2,1,3,2,4,1,2,3,4,2,4,4,5]
function output(rule: number, cross: number) {
  return (rule >> (6*(cross >> 4) + classes[cross & 15])) & 1
}

test('all 4096 truth tables, all 32 crosses and the colour-exchange conjugacy', () => {
  for (let rule=0; rule<4096; rule++) {
    const dual = exchange(rule)
    expect(exchange(dual)).toBe(rule)
    for (let cross=0; cross<32; cross++) {
      const actual = transition(rule, cross>>4, cross&1, cross>>1&1, cross>>2&1, cross>>3&1)
      expect(actual).toBe(output(rule,cross))
      expect(output(dual,31-cross)).toBe(1-actual)
    }
  }
})

test('row-major packing covers bits 31 and 32, both ends of a row and the last cell', () => {
  const cells = new Uint8Array(4096)
  for (const p of [0,31,32,63,64,4095]) cells[p]=1
  const expected = new Uint32Array(128)
  expected[0]=expected[1]=0x80000001
  expected[2]=1
  expected[127]=0x80000000
  expect(pack(cells)).toEqual(expected)
})

function roughness(a: Uint8Array) {
  let changes=0
  for (let y=0; y<64; y++) for (let x=0; x<64; x++) {
    const p=64*y+x
    changes += a[p] ^ a[64*y + (x+1)%64]
    changes += a[p] ^ a[(p+64)%4096]
  }
  return changes/8192
}

test('every packed rule agrees with the scalar torus over two generations', () => {
  const cells=pattern(seeds.indexOf('Noise'),64,1729)
  const bits=pack(cells)
  const a=new Uint8Array(4096), b=new Uint8Array(4096)
  const pa=new Uint32Array(128), pb=new Uint32Array(128)
  const initial=roughness(cells)
  for (let rule=0; rule<4096; rule++) {
    evolve(rule,cells,a)
    expect(wordStep(rule,bits,pa)).toBe(initial)
    expect(pa).toEqual(pack(a))
    evolve(rule,a,b)
    expect(wordStep(rule,pa,pb)).toBe(roughness(a))
    expect(pb).toEqual(pack(b))
  }
})

test('the landscape metric averages input frames 12–17 and respects exchange', () => {
  const cells=pattern(seeds.indexOf('Sparse'))
  const scores=metrics(cells), inverted=metrics(cells.map(x=>1-x))
  for (let rule=0; rule<4096; rule++) {
    expect(scores[rule]).toBe(inverted[exchange(rule)])
  }
  for (const rule of [0,1,252,453,461,1121,1739,4095]) {
    let a=cells.slice(), b=new Uint8Array(4096), mean=0
    for (let t=0; t<18; t++) {
      if (t>=12) mean+=roughness(a)/6
      evolve(rule,a,b)
      const tmp=a; a=b; b=tmp
    }
    expect(scores[rule]).toBeCloseTo(mean,6)
  }
})

test('the two 6-bit Gray axes place every rule once with one-bit adjacency', () => {
  const inverse=(n:number)=>ungray(n&63)+64*ungray(n>>6)
  const coordinates=new Set<number>()
  for (let n=0; n<4096; n++) {
    const i=inverse(n)
    coordinates.add(i)
    expect(gray(i&63)+64*gray(i>>6)).toBe(n)
  }
  expect(coordinates.size).toBe(4096)
  for (let i=0; i<64; i++) {
    const diff=gray(i)^gray((i+1)%64)
    expect(diff>0 && (diff & (diff-1))===0).toBe(true)
  }
})

test('the catalogue agrees with the proof CSV on each numbered rule', () => {
  const rows=csv.trim().split(/\r?\n/).slice(1)
  expect(rows).toHaveLength(336)
  const seen=new Set<number>()
  for (const line of rows) {
    const [id,host,dual,name,alt,,,proof,status]=line.split(',')
    const a=Number(host), b=Number(dual)
    expect(Number(id)).toBe(Math.min(a,b))
    expect(exchange(a)).toBe(b)
    // The display uses a dash for an empty B or S list. The CSV leaves it blank.
    expect(notation(a).replaceAll('–','')).toBe(name)
    expect(notation(b).replaceAll('–','')).toBe(alt)
    for (const n of new Set([a,b])) {
      expect(seen.has(n)).toBe(false)
      seen.add(n)
      expect(proofs[n]).toBe(proof)
      expect(bounded(n)).toBe(status==='excluded')
      expect(masks[n][3]).toBe(status==='H')
    }
  }
  expect(rules.filter(n=>!seen.has(n)).every(n=>proofs[n]==='')).toBe(true)
})

test('confinement agrees with both geometric criteria in the finite-start paper, §10', () => {
  // Evaluate the plain cross patterns in Propositions 6 and 7 without
  // using the engine's bit mask. A centre in state 1 contributes 16.
  const square=(n:number)=>[output(n,0),output(n,31)].every(background=>
    background ? output(n,30)===output(n,31) : output(n,1)===output(n,0))
  const diamond=(n:number)=>output(n,0)===1 &&
    [1,3,7,19,23,31].every(cross=>output(n,cross)===0) &&
    (!output(n,15) || (!output(n,16) && !output(n,17)))
  for (const n of rules) {
    expect(bounded(n)).toBe(square(n) || diamond(n) || diamond(exchange(n)))
  }
  expect(rules.filter(square)).toHaveLength(1536)
  expect(rules.filter(diamond)).toHaveLength(20)
})

test('filters count numbered rules and exchange classes separately', () => {
  expect(rules).toEqual(Array.from({length:4096},(_,i)=>i))
  for (const n of rules) expect(masks[n]).toEqual(masks[exchange(n)])
  const classes=(i:number)=>pairs.filter(n=>masks[n][i]).length
  const filters=Object.fromEntries(named.map((name,i)=>[name,[counts[i],classes(i)]]))
  expect(filters).toEqual({
    'All rules':[4096,2080], 'Halting test':[650,335], 'Intrinsic':[26,13],
    'Finite starts':[4,2], 'Fixed exterior':[152,82], 'Confined':[1576,804],
    'Self-exchange':[64,64], 'Cook hypothesis':[2,1], 'Unclassified':[3444,1744],
  })
  const selected=(label:string)=>rules.filter(n=>masks[n][named.indexOf(label)])
  expect(selected('Finite starts').map(toWolfram)).toEqual([595,603,1055,1087])
  expect(selected('Cook hypothesis').map(toWolfram)).toEqual([1283,1785])
  expect(selected('Cook hypothesis').every(n=>!masks[n][1])).toBe(true)
  expect(selected('Intrinsic').filter(bounded)).toHaveLength(22)
  expect(pairs.filter(n=>proofs[n]==='F')).toHaveLength(296)
  expect(pairs.filter(n=>proofs[n]==='G')).toHaveLength(26)
})

test('exchange classes are ordered by their smaller Wolfram number', () => {
  const labels=pairs.map(toWolfram)
  expect(labels).toHaveLength(2080)
  expect(labels).toEqual([...new Set(labels)].sort((a,b)=>a-b))
  for (const n of rules) {
    expect(toWolfram(pairKey[n])).toBe(Math.min(toWolfram(n),toWolfram(exchange(n))))
  }
})
