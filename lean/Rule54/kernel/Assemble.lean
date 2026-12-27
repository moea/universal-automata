import Builder
import Specification

/-! Match each pair of jumps with its exact fixture. The last declaration requires the concatenation of the generated keys to agree with BulkCases.keys by kernel conversion. -/
namespace Replay
open Lean Rule54Lean.BulkCases

def All (ks : List Key) := ∀ k ∈ ks, (spec k).Valid
theorem empty : All [] := by simp [All]
theorem more (k : Key) (ks : List Key) (h : (spec k).Valid) (hs : All ks) : All (k::ks) :=
  List.forall_mem_cons.mpr ⟨h,hs⟩
theorem append (ks ls : List Key) (h : All ks) (g : All ls) : All (ks++ls) :=
  List.forall_mem_append.mpr ⟨h,g⟩

def keyExpr : Key → Expr
  | .west r n j => mkApp3 (mkConst ``Key.west) (lit r) (lit n) (lit j)
  | .eastward r n => mkApp2 (mkConst ``Key.eastward) (lit r) (lit n)
  | .passive n => mkApp (mkConst ``Key.passive) (lit n)
  | .active => mkConst ``Key.active
  | .overflow => mkConst ``Key.overflow
  | .head r => mkApp (mkConst ``Key.head) (lit r)
  | .writer d h b i => mkApp4 (mkConst ``Key.writer) (lit d) (lit h) (toExpr b) (lit i)

def truth := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)

partial def casesFor (ks : Array Key) (lo n : Nat) (t p : Expr) (rest : Expr × Expr) : Expr × Expr :=
  let l := t.appFn!.appArg!
  let r := t.appArg!
  if n > 1 then
    let right := casesFor ks (lo+n/2) (n-n/2) r (mkProj ``And 1 p) rest
    casesFor ks lo (n/2) l (mkProj ``And 0 p) right
  else
    let a := l.getAppArgs
    let b := r.getAppArgs
    let key := keyExpr (ks[lo]?.getD .active)
    let cert := mkAppN (mkConst ``finish) #[key,a[0]!,a[1]!,a[2]!,b[1]!,b[2]!,a[3]!,b[3]!,p,truth]
    (mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Key) key rest.1,
     mkApp4 (mkConst ``more) key rest.1 cert rest.2)

def makeCases (lo count : Nat) : CoreM Unit := do
  let src := Name.num `Replay.jumps lo
  let t := (← getConstInfo src).type
  let init := (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Key), mkConst ``empty)
  let (ks,p) := casesFor keys.toArray lo count t (mkConst src) init
  addDecl (.thmDecl {name := Name.num `Replay.cases lo,levelParams:=[],type:=mkApp (mkConst ``All) ks,value:=p})

def makeFull (stride : Nat) : CoreM Unit := do
  let mut ks := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Key)
  let mut p := mkConst ``empty
  for i in [: (keys.length+stride-1)/stride] do
    let name := Name.num `Replay.cases (((keys.length-1)/stride-i)*stride)
    let t := (← getConstInfo name).type.appArg!
    p := mkApp4 (mkConst ``append) t ks (mkConst name) p
    ks := mkApp3 (mkConst ``List.append [.zero]) (mkConst ``Key) t ks
  addDecl (.thmDecl {name := `Replay.allKeys,levelParams:=[],type:=mkApp (mkConst ``All) (mkConst ``keys),value:=p})
end Replay
