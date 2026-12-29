import AnyTick

/-! The same single-state program halts on a marked input and
moves forever on the empty tape. -/
namespace CA.Strong.Example
open Rule54Lean Tag SourceMachine U15Universal Gate.Node.System

def search : Machine (Fin 1) := fun q b =>
  if b then none else some ⟨false,.right,q⟩

def initial (b : Bool) : Fin 1 × Tape := (0,⟨[],b,[]⟩)

theorem marked : ∃ k, StopsIn (sourceStep search) k (initial true) :=
  ⟨0,.stop rfl⟩

theorem forever : ¬∃ k, StopsIn (sourceStep search) k (initial false) := by
  have no (k : Nat) (s : Fin 1 × Tape) (empty : s.2.head=false ∧ s.2.right=[]) :
      ¬ StopsIn (sourceStep search) k s := by
    intro stop
    induction stop with
    | stop h => simp [sourceStep,search,empty.1] at h
    | more h _ ih =>
      simp [sourceStep,search,empty.1] at h
      apply ih
      rw [←h]
      simp [moveHead,writeCell,empty.2]
  rintro ⟨k,h⟩
  exact no k _ ⟨rfl,rfl⟩ h

def sample (b : Bool) :=
  let w := word search (initial b)
  let R := extent search (initial b)
  let p := cell search (initial b)
  let site := (Gate.Node.Row.initial 0).headD (0,0)
  (w.width,w.T,R.log2,p 0 0,p site.1 site.2,p (R+1) 0)

#eval [sample true,sample false]
open Gate Gate.Node Fabric Wire

def probeDifference (query : Bool → Scene) (move : Point) :=
  let w := word search (initial true)
  let v := word search (initial false)
  let lanes := (List.range w.width).flatMap fun i => (List.finRange 10).map fun j => (i,j)
  (lanes.find? fun (i,j) => w.letter i j != v.letter i j).map fun (i,j) =>
    let atInput := alongLine (Loader.anchor (translate 1) j) .Y
          (-16-((w.T+3*i : Nat):Int)*Fabric.Q)
    let site := (pose atInput .Y H).headD (0,0)
    let p := (site.1 - move.1,site.2 - move.2)
    (i,j,p,query true p.1 p.2,query false p.1 p.2)

def difference := probeDifference (fun b => cell search (initial b)) (0,0)
def anyTickDifference := probeDifference (fun b => AnyTick.cell search (initial b))
  (observeOrigin.1 + AnyTick.aim.1, observeOrigin.2 + AnyTick.aim.2)

#eval difference
#eval anyTickDifference

-- List lengths before any deduplication, in marked and blank order.
#eval [true,false].map fun b => (packets (word search (initial b))).length
-- Lengths of the intermediate compiler outputs in §7.
open U15BiTag U15Layout U15Print Clockwise

/-- The four rotations and the six rows of pair operations in §7.2. -/
theorem operation_lengths :
    (alphabet.map (fun a => (rotOp alphabet (controls 1) a).length)) = [4,14,24,34] ∧
    (controls 1).map (fun e => (alphabet.map (fun a =>
      (pairOp alphabet (controls 1) (program search) e a).length)).sum) =
      [326,601,496,781,686,756] := by
  decide +kernel

theorem queue_lengths :
    [true,false].map (fun b =>
      (nwEncoding (initial b).1 (initial b).2).map (fun s =>
        (frame alphabet (controls 1) s).length)) = [[80,5,35],[40,5,35]] := by
  decide +kernel

def detail (b : Bool) :=
  let ops := entries alphabet (controls 1) (program search)
  let p := U15Layout.code ops
  let f := frames alphabet (controls 1) (nwEncoding (initial b).1 (initial b).2)
  let l := haltCode ++ U15Index.virgin p ++ [true]
  let r := tokens f
  (ops.length,(ops.map List.length).sum,p.length,f.length,
   l.length,r.length,l.count true,r.count true)

#eval [detail true, detail false]

/-- The replacement terminal distinguishes the same two inputs at a
single fixed site, without any restriction on the observation time. -/
theorem anyTickFires :
    ∃ t, run hostRule t (draw (AnyTick.sites search (initial true))) 0 0 = true :=
  (AnyTick.rule _ _).mp marked

theorem anyTickSilent (t : Nat) :
    run hostRule t (draw (AnyTick.sites search (initial false))) 0 0 = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => forever ((AnyTick.rule _ _).mpr ⟨t,h⟩)

theorem anyTickDifferent :
    AnyTick.sites search (initial true) ≠ AnyTick.sites search (initial false) := by
  intro eq
  obtain ⟨t,h⟩ := anyTickFires
  rw [eq,anyTickSilent] at h
  exact Bool.false_ne_true h
end CA.Strong.Example
