import Lean
import Jump

/-! The generator reads the witness as hints. It constructs ordinary proof terms from basic and combine. Lean checks each declaration added by addDecl. -/
namespace Replay
open Lean Rule54Lean.BulkCases

structure Cache where
  words : Std.HashMap Nat Expr := {}
  jumps : Std.HashMap Nat Expr := {}
abbrev Gen := StateM Cache
abbrev lit := mkRawNatLit
def refl (i : Nat) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (lit i)
def fld (bs : ByteArray) (i j : Nat) := readField bs (28*i+4*j)
partial def word (bs : ByteArray) (i : Nat) : Gen Expr := do
  if let some t := (← get).words[i]? then return t
  let t ← if i < 16 then pure (mkApp (mkConst ``Tree.leaf) (lit i))
      else do pure (mkApp2 (mkConst ``Tree.fork) (← word bs (fld bs i 0)) (← word bs (fld bs i 1)))
  modify fun s => {s with words := s.words.insert i t}
  return t

partial def proof (bs : ByteArray) (i : Nat) : Gen Expr := do
  if let some t := (← get).jumps[i]? then return t
  let f := fld bs i
  let l := fld bs (f 0)
  let r := fld bs (f 1)
  let o := fld bs (f 2)
  let t ← if f 3 == 1 then
    pure (mkApp8 (mkConst ``basic) (lit (l 0)) (lit (l 1)) (lit (r 0)) (lit (r 1))
      (lit (o 0)) (lit (o 1)) (refl (o 0)) (refl (o 1)))
  else do
    let args ← #[l 0,l 1,r 0,r 1,l 2,fld bs (f 4) 2,r 2,o 0,o 1].mapM (word bs)
    let ps ← #[f 0,f 4,f 1,f 5,f 6].mapM (proof bs)
    pure (mkAppN (mkApp (mkConst ``combine) (lit (f 3 - 2))) (args ++ ps))
  modify fun s => {s with jumps := s.jumps.insert i t}
  return t

def pair (x y : Expr × Expr) : Expr × Expr :=
  (mkAnd x.1 y.1, mkApp4 (mkConst ``And.intro) x.1 y.1 x.2 y.2)

partial def batch (bs rs : ByteArray) (lo n : Nat) : Gen (Expr × Expr) := do
  if n > 1 then return pair (← batch bs rs lo (n/2)) (← batch bs rs (lo+n/2) (n-n/2))
  let i := readField rs (lo*12+4)
  let j := readField rs (lo*12+8)
  let make (x : Nat) : Gen (Expr × Expr) := do
    let t ← #[fld bs x 0, fld bs x 1, fld bs x 2].mapM (word bs)
    return (mkAppN (mkApp (mkConst ``J) (lit (fld bs x 3-1))) t, ← proof bs x)
  return pair (← make i) (← make j)

def makeJumps (folder : System.FilePath) (lo count : Nat) : CoreM Unit := do
  let bs ← IO.FS.readBinFile (folder / "nodes.txt")
  let rs ← IO.FS.readBinFile (folder / "roots.txt")
  let ((ty,p),c) := (batch bs rs lo count).run {}
  IO.println s!"{lo}..{lo+count}: {c.jumps.size} jumps, {c.words.size} trees"
  addDecl (.thmDecl {name := Name.num `Replay.jumps lo, levelParams:=[], type:=ty, value:=p})
end Replay
