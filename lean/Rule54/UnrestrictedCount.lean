import UnrestrictedCensus
import UnrestrictedIntrinsic
import Unrestricted110
import WindowStamp

/-! A common effective input interface and one notion of unrestricted
pattern occurrence for the entire lower bound. Only the last pair of
rules depends on Cook's compiler. -/
namespace CA.Weak
open Detector

/-- All constructors contain only finite data. In addition to a
three-word encoder or a table on the interpreter's 32 tape symbols,
a queue stamp can restrict the variable source to one fixed band. -/
inductive Plan where
  | stamp (e : Encoder) (s : Stamp)
  | window (w : WindowStamp)
  | blocks (w : Int) (hw : 0 < w) (tile : AlarmMachine.Cell → Index w → Index w → Bool)

def Plan.output : Plan → Instance → Nat → Option (Config Bool)
  | .stamp e s, z, t => (e.output z t).map fun w => s.paint w.read
  | .window w, z, _ => some (w.start z)
  | .blocks w hw tile, z, _ =>
    let a := Alarm.seed AlarmMachine.blank (AlarmMachine.start z)
    some fun x y => tile (a (x/w) (y/w)) (residue x w hw) (residue y w hw)

/-- The budget t concerns the compiler alone. Every successful output
must give exactly the same answer at unrestricted elementary times k
and integer translates (X,Y). -/
def Detects (r : Rule) (e : Plan) (l : List (Int × Int × Bool)) : Prop :=
  ∀ z : Instance, (∃ t a, e.output z t = some a) ∧ ∀ t a, e.output z t = some a →
    (z.halts ↔ ∃ (k : Nat) (X Y : Int), ∀ p ∈ l,
      iter r.ca.step k a (X+p.1) (Y+p.2.1) = p.2.2)

def PatternReduction (r : Rule) : Prop :=
  ∃ e l, l ≠ [] ∧ Detects r e l

namespace PatternReduction
open Rule54Lean

private theorem diverges : ∃ z : Instance, ¬z.halts := by
  let m : Tag.Machine (Fin 1) := fun _ _ => some ⟨false,.right,0⟩
  have no (k : Nat) (x : Fin 1 × SourceMachine.Tape) :
      ¬Tag.StopsIn (U15Universal.sourceStep m) k x := by
    induction k generalizing x with
    | zero =>
      intro h
      cases h with | stop e => simp [U15Universal.sourceStep,m] at e
    | succ k ih =>
      intro h
      cases h with | more _ h => exact ih _ h
  refine ⟨⟨1,m,0,⟨[],false,[]⟩⟩,?_⟩
  rintro ⟨k,h⟩
  exact no k _ h

variable {r : Rule}

theorem nonempty {e : Plan} {l : List (Int × Int × Bool)}
    (h : Detects r e l) : l ≠ [] := by
  rintro rfl
  obtain ⟨z,nh⟩ := diverges
  obtain ⟨t,a,ha⟩ := (h z).1
  exact nh (((h z).2 t a ha).mpr ⟨0,0,0,by simp⟩)

theorem of_detects {e : Plan} {l : List (Int × Int × Bool)}
    (h : Detects r e l) : PatternReduction r :=
  ⟨e,l,nonempty h,h⟩

theorem queue {n : Nat} (h : Observes r n) : PatternReduction r := by
  obtain ⟨s,l,_,f⟩ := h
  apply of_detects (e := .stamp .queue s) (l := l)
  intro z
  refine ⟨⟨0,Occurrence.start s z,rfl⟩,?_⟩
  intro t a ha
  change some (Occurrence.start s z) = some a at ha
  rw [← Option.some.inj ha]
  exact f z

theorem intrinsic (h : Alarm.Recognises AlarmMachine.blank AlarmMachine.start r) :
    PatternReduction r := by
  obtain ⟨w,φ,l,hw,ne,_,_,f⟩ := h
  refine ⟨.blocks w hw (fun b x y => φ b x.val y.val),l,ne,fun z => ?_⟩
  let a := enc w φ (Alarm.seed AlarmMachine.blank (AlarmMachine.start z))
  refine ⟨⟨0,a,rfl⟩,?_⟩
  intro t v hv
  change some a = some v at hv
  rw [← Option.some.inj hv]
  exact f z

theorem counter (h : Unrestricted110.supports r) : PatternReduction r := by
  obtain ⟨p,s,l,len,f⟩ := h
  refine ⟨.stamp (.counter p) s,l,fun e => by simp [e] at len,fun z => ?_⟩
  obtain ⟨⟨t,w,hw⟩,g⟩ := f z
  refine ⟨⟨t,s.paint w.read,by simp [Plan.output,Encoder.output,hw]⟩,?_⟩
  intro j a ha
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact g j b hb

theorem pair (n : Nat) (hn : n ∈ allRules) :
    PatternReduction (Rule.ofNat n) ∧ PatternReduction (Rule.ofNat n).exch := by
  rw [allRules,List.append_assoc,List.mem_append] at hn
  rcases hn with h|h
  · obtain ⟨a,b⟩ := Alarm.catalogue h
    exact ⟨intrinsic a,intrinsic b⟩
  · obtain ⟨a,b⟩ := unrestricted_pair n h
    exact ⟨queue a,queue b⟩

end PatternReduction

/-- The entire unconditional census, at any position and any time. -/
theorem unrestricted_bound : BoundFor PatternReduction allRules 335 650 :=
  BoundFor.all PatternReduction.pair

/-- Cook's premise adds the 28 by 9 patterns for 1121 and 1949. -/
theorem unrestricted_lower_bound (cook : Cook) : BoundFor PatternReduction augmented 336 652 :=
  BoundFor.add1121 PatternReduction.pair
    ⟨PatternReduction.counter (Unrestricted110.representative cook),
     PatternReduction.counter (Unrestricted110.exchanged cook)⟩

end CA.Weak
