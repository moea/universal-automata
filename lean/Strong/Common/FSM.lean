import Long
/-! One fixed transducer. Its actual transition uses no natural numbers
other than the fixed finite state alphabet. Restart is the physical
dyadic clock edge. Idle is the complement of the selected residue. -/
namespace Stream15.Controller
open Rule54Lean Tag SourceMachine Hardware

deriving instance DecidableEq for Mode

structure Header where
  q : State
  scan : Bool
  deriving DecidableEq

structure Core where
  hd : Header
  d : Dir
  s : Mode
  deriving DecidableEq

def arm (h : Header) : Option Core :=
  (u15 h.q h.scan).map fun a => ⟨⟨a.next,false⟩,a.dir,.wait a.write⟩

def enters : Mode → Bool
  | .wait _ => true
  | _ => false

def update (x : Core) (v : Sample) : Core × Sample :=
  let z := tick x.d x.s v
  let b := if enters x.s && valid v then take x.d (side v) else x.hd.scan
  (⟨⟨x.hd.q,b⟩,x.d,z.1⟩,z.2)

def transduce (c : Core) : List Sample → Core × List Sample
  | [] => (c,[])
  | v::vs =>
    let z := update c v
    let t := transduce z.1 vs
    (t.1,z.2::t.2)

theorem protocol (c : Core) (vs : List Sample) :
    let t := transduce c vs
    (t.1.hd.q = c.hd.q ∧ t.1.d = c.d) ∧
    (t.1.s,t.2) = play c.d c.s vs ∧
    t.1.hd.scan = if enters c.s then latch c.d vs || (c.hd.scan && !(vs.any valid))
      else c.hd.scan := by
  induction vs generalizing c with
  | nil => cases c with
    | mk h d s => cases s <;> simp [transduce,enters,latch,play]
  | cons v vs ih =>
    have k := ih (update c v).1
    dsimp only at k ⊢
    refine ⟨k.1,?_,?_⟩
    · have a := congrArg Prod.fst k.2.1
      have b := congrArg Prod.snd k.2.1
      dsimp only at a b
      simp only [transduce,play,a,b]
      rfl
    · simp only [transduce,k.2.2]
      rcases c with ⟨h,d,s⟩
      cases v with
      | none => cases s <;> simp [update,tick,enters,valid,latch]
      | some v =>
        rcases v with ⟨x,last⟩
        cases s <;> cases last <;> simp [update,tick,consume,enters,valid,side,latch]

def compute (h : Header) (xs : List Sample) : Option Output :=
  (arm h).map fun c =>
    let t := transduce c xs
    ⟨t.1.hd.q,t.1.hd.scan,t.1.s,t.2⟩

theorem evaluate_eq (h : Header) (xs : List Sample) :
    compute h xs = evaluate h.q h.scan xs := by
  unfold compute arm evaluate
  cases e : u15 h.q h.scan with
  | none => rfl
  | some a =>
    let c : Core := ⟨⟨a.next,false⟩,a.dir,.wait a.write⟩
    have r := protocol c xs
    dsimp only at r
    have e1 := congrArg Prod.snd r.2.1
    have e2 := congrArg Prod.fst r.2.1
    change some (Output.mk (transduce c xs).1.hd.q (transduce c xs).1.hd.scan
      (transduce c xs).1.s (transduce c xs).2) = _
    rw [r.1.1,r.2.2]
    dsimp only at e1 e2
    rw [e1,e2]
    simp [c,enters]

/-- sample is a whole opportunity, even when all four wires are zero.
`active=false` suppresses the two unselected slots of each group. -/
structure Pin where
  edge : Bool
  active : Bool
  sample : Sample
  deriving DecidableEq

structure Result where
  state : Option Core
  write : Sample
  hit : Bool
  deriving DecidableEq

def transition (c : Option Core) (i : Pin) : Result :=
  match c with
  | none => ⟨none,none,false⟩
  | some x =>
    let k := if i.edge then arm x.hd else some x
    match k with
    | none => ⟨none,none,true⟩
    | some y =>
      if i.active then
        let v := update y i.sample
        ⟨some v.1,v.2,false⟩
      else ⟨some y,none,false⟩

def ready (h : Header) : Core := ⟨h,.left,.done⟩

theorem idle (c : Option Core) (v : Sample) :
    transition c ⟨false,false,v⟩ = ⟨c,none,false⟩ := by cases c <;> rfl

def slots (c : Option Core) : List Sample → Option Core × List Sample
  | [] => (c,[])
  | x::xs =>
    let t := transition c ⟨false,true,x⟩
    let r := slots t.state xs
    (r.1,t.write::r.2)

theorem serial (c : Core) (xs : List Sample) : slots (some c) xs =
    (some (transduce c xs).1,(transduce c xs).2) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [slots,transition,Bool.false_eq_true,ite_false,ite_true,ih,transduce]

def run (c : Core) (v : Sample) (vs : List Sample) : Option Output :=
  let t := transition (some c) ⟨true,true,v⟩
  let r := slots t.state vs
  r.1.map fun y => ⟨y.hd.q,y.hd.scan,y.s,t.write::r.2⟩

theorem first_hit (c : Core) (v : Sample) :
    (transition (some c) ⟨true,true,v⟩).hit = true ↔
      u15 c.hd.q c.hd.scan = none := by
  simp only [transition,arm,ite_true]
  cases u15 c.hd.q c.hd.scan <;> simp

theorem dead (vs : List Sample) : (slots none vs).1 = none := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ih

theorem acts (c : Core) (v : Sample) (vs : List Sample) :
    run c v vs = evaluate c.hd.q c.hd.scan (v::vs) := by
  rw [←evaluate_eq c.hd]
  unfold run compute
  cases e : arm c.hd with
  | none => simp [transition,e,dead]
  | some a => simp [transition,e,serial,transduce]

#print axioms acts
#print axioms first_hit
end Stream15.Controller
