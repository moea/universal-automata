import Lean
import Builder
import InteriorFixtures

/-! Build the proof terms from upstream's witnesses. A record is a pair of
blocks with its outcome, and two records that share a block give a triple. -/
namespace Interior
open Lean Rule54Lean.BulkCases Replay

structure Memo where
  base : Replay.Cache := {}
  pairs : Std.HashMap Nat Expr := {}
  triples : Std.HashMap (Nat × Nat) Expr := {}
abbrev Make := StateM Memo

def tree (bs : ByteArray) (i : Nat) : Make Expr := do
  let s ← get
  let (e,c) := (word bs i).run s.base
  set {s with base := c}
  return e
def jump (bs : ByteArray) (i : Nat) : Make Expr := do
  let s ← get
  let (e,c) := (proof bs i).run s.base
  set {s with base := c}
  return e

def truth := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
def enough (k : Nat) := mkApp (mkConst ``bigEnough) (lit (k-4))

/-! A record at level k+1 covers 2^k ticks. Triples of records at level 5
are evaluated directly. -/
mutual
partial def pairOf (bs : ByteArray) (n : Nat) : Make Expr := do
  if let some e := (← get).pairs[n]? then return e
  let f := fld bs n
  let k := f 3 - 2
  let l := fld bs (f 0)
  let m := fld bs (f 4)
  let r := fld bs (f 1)
  let ts ← #[l 0,l 1,r 0,r 1,l 2,m 2,r 2].mapM (tree bs)
  let js ← #[f 0,f 4,f 1].mapM (jump bs)
  let cs := #[← tripleOf bs (f 0) (f 4),← tripleOf bs (f 4) (f 1),← tripleOf bs (f 5) (f 6)]
  let e := mkAppN (mkApp2 (mkConst ``pair) (lit k) (enough k)) (ts ++ js ++ cs)
  modify fun s => {s with pairs := s.pairs.insert n e}
  return e

partial def tripleOf (bs : ByteArray) (n n' : Nat) : Make Expr := do
  if let some e := (← get).triples[(n,n')]? then return e
  let f := fld bs n
  let g := fld bs n'
  let e ← if f 3 ≤ 5 then
      let ts ← #[f 0,f 1,g 1].mapM (tree bs)
      pure (mkApp (mkAppN (mkConst ``leaf) ts) truth)
    else do
      let k := f 3 - 2
      let l := fld bs (f 0)
      let m := fld bs (f 1)
      let r := fld bs (g 1)
      let ts ← #[l 0,l 1,m 0,m 1,r 0,r 1,fld bs (f 4) 2,m 2,fld bs (g 4) 2].mapM (tree bs)
      let js ← #[f 4,f 1,g 4].mapM (jump bs)
      let ps := #[← pairOf bs n,← pairOf bs n',← tripleOf bs (f 6) (g 5)]
      pure (mkAppN (mkApp2 (mkConst ``seam) (lit k) (enough k)) (ts ++ js ++ ps))
  modify fun s => {s with triples := s.triples.insert (n,n') e}
  return e
end

structure Family where
  term : Expr
  key : Nat → Key

def families : Nat → Family := fun n =>
  let num := fun (c : Name) (a b : Nat) => mkApp2 (mkConst c) (lit a) (lit b)
  if n < 6 then
    let k := if n < 3 then 2 else 18
    ⟨num ``west k (n%3),west k (n%3)⟩
  else if n < 8 then
    let k := if n = 6 then 2 else 18
    ⟨mkApp (mkConst ``eastward) (lit k),eastward k⟩
  else if n = 8 then ⟨mkConst ``passive,passive⟩
  else if n = 9 then ⟨mkConst ``single,single⟩
  else if n < 18 then ⟨mkApp3 (mkConst ``writer) (lit 6) (mkConst ``false) (lit (n-10)),writer 6 false (n-10)⟩
  else if n < 24 then ⟨mkApp3 (mkConst ``writer) (lit 6) (mkConst ``true) (lit (n-18)),writer 6 true (n-18)⟩
  else ⟨mkApp3 (mkConst ``writer) (lit 2) (mkConst ``true) (lit (n-24)),writer 2 true (n-24)⟩

def keyExpr : Key → Expr
  | .west r n j => mkApp3 (mkConst ``Key.west) (lit r) (lit n) (lit j)
  | .eastward r n => mkApp2 (mkConst ``Key.eastward) (lit r) (lit n)
  | .passive n => mkApp (mkConst ``Key.passive) (lit n)
  | .active => mkConst ``Key.active
  | .overflow => mkConst ``Key.overflow
  | .head r => mkApp (mkConst ``Key.head) (lit r)
  | .writer d h b i => mkApp4 (mkConst ``Key.writer) (lit d) (lit h) (toExpr b) (lit i)

partial def runs (bs rs : ByteArray) (index : Key → Nat) (f : Family) (lo n : Nat) : Make Expr := do
  if n > 1 then
    let m := n/2
    return mkAppN (mkConst ``Run.append) #[f.term,lit lo,lit m,lit (n-m),
      ← runs bs rs index f lo m,← runs bs rs index f (lo+m) (n-m)]
  let key := f.key lo
  let i := index key
  let l := readField rs (12*i+4)
  let r := readField rs (12*i+8)
  let k := fld bs l 3 - 1
  let ts ← #[fld bs l 0,fld bs l 1,fld bs r 1].mapM (tree bs)
  let cert := mkAppN (mkConst ``finish) (#[keyExpr key,lit k] ++ ts ++ #[← tripleOf bs l r,truth])
  return mkApp3 (mkConst ``Run.one) f.term (lit lo) cert

instance : Hashable Key where
  hash k := hash (toString (repr k))

def makeRun (folder : System.FilePath) (name : Name) (family lo n : Nat) : CoreM Unit := do
  let bs ← IO.FS.readBinFile (folder / "nodes.txt")
  let rs ← IO.FS.readBinFile (folder / "roots.txt")
  let mut index : Std.HashMap Key Nat := {}
  for (k,i) in keys.zipIdx do index := index.insert k i
  let table := index
  let f := families family
  let (e,c) := (runs bs rs (fun k => table[k]!) f lo n).run {}
  IO.println s!"{name}: {n} collisions, {c.base.jumps.size} jumps, {c.pairs.size} pairs, {c.triples.size} triples"
  let type := mkApp3 (mkConst ``Run) f.term (lit lo) (lit n)
  addDecl (.thmDecl {name := name, levelParams := [], type := type, value := e})
end Interior
