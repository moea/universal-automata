import SparseCatalogue
import UnrestrictedCount
import SparseBand
import FourCells

/-! Short tests and finite changes are properties of one reduction.
The reference plane is itself the output of the same finite plan. -/
namespace CA.Weak
open Occurrence.Sparse

/-- The machine with one state, a blank tape and no transitions. -/
def reference : Instance := ⟨1,fun _ _ => none,0,⟨[],false,[]⟩⟩

/-- Fix a reference input before quantifying over the varying input.
The size of the square of disagreement may depend on the latter. -/
def Plan.fixedExterior (e : Plan) : Prop :=
  ∃ b, e.output reference 0 = some b ∧
    ∀ z t a, e.output z t = some a → Alarm.Outside a b

/-- The budget counts specified sites, irrespective of their separation.
An exterior condition applies to exactly the plan used by the detector. -/
def PatternWithin (k : Nat) (Q : Plan → Prop) (r : Rule) : Prop :=
  ∃ e l, l ≠ [] ∧ l.length ≤ k ∧ Detects r e l ∧ Q e

namespace PatternWithin
variable {k m : Nat} {Q Q' : Plan → Prop} {r : Rule}

theorem weaken (h : PatternWithin k Q r) (bound : k ≤ m)
    (imp : ∀ e, Q e → Q' e) : PatternWithin m Q' r := by
  obtain ⟨e,l,ne,len,d,q⟩ := h
  exact ⟨e,l,ne,Nat.le_trans len bound,d,imp e q⟩

private theorem outside {a b c : Config Bool} (ha : Alarm.Outside a c) (hb : Alarm.Outside b c) :
    Alarm.Outside a b := by
  obtain ⟨s,h⟩ := ha
  obtain ⟨t,g⟩ := hb
  exact ⟨max s t,fun x y out => (h x y (by omega)).trans (g x y (by omega)).symm⟩

theorem intrinsic (h : IntrinsicallyUniversal r.ca) : PatternWithin 4 Plan.fixedExterior r := by
  obtain ⟨w,D,φ,a,b,hw,_,_,_,finite,f⟩ := FourCells.four h
  let e := Plan.blocks w hw (fun c x y => φ c x.val y.val)
  let plane := fun z => enc w φ (Alarm.seed AlarmMachine.blank (AlarmMachine.start z))
  have eq (z t v) (hv : e.output z t = some v) : plane z = v := Option.some.inj hv
  refine ⟨e,FourCells.stamps D a b,by simp [FourCells.stamps],by simp [FourCells.stamps],
    fun z => ⟨⟨0,plane z,rfl⟩,fun t v hv => ?_⟩,plane reference,rfl,fun z t v hv => ?_⟩
  · rw [← eq z t v hv]
    exact f z
  · rw [← eq z t v hv]
    exact outside (finite z) (finite reference)

theorem circuit (h : CircuitOccurrence.Recognises r) : PatternWithin 12 Plan.fixedExterior r := by
  obtain ⟨s,c,bound,tails,hit⟩ := h
  obtain ⟨l,len,f⟩ := Observes.circuit_list hit bound
  let e := Plan.stamp .queue s
  have eq (z t v) (hv : e.output z t = some v) : Occurrence.start s z = v :=
    Option.some.inj hv
  have d : Detects r e l := by
    intro z
    refine ⟨⟨0,Occurrence.start s z,rfl⟩,fun t v hv => ?_⟩
    rw [← eq z t v hv]
    exact f z
  refine ⟨e,l,PatternReduction.nonempty d,len,d,Occurrence.start s reference,rfl,fun z t v hv => ?_⟩
  rw [← eq z t v hv]
  exact tails z reference

theorem direct {w : WindowStamp} (h : Reads r w.paint) (q : Q (.window w)) :
    PatternWithin 11 Q r := by
  obtain ⟨l,len,f⟩ := h
  have d : Detects r (.window w) l := by
    intro z
    refine ⟨⟨0,w.start z,rfl⟩,fun t v hv => ?_⟩
    change some (w.start z) = some v at hv
    rw [← Option.some.inj hv]
    exact f z
  exact ⟨_,l,PatternReduction.nonempty d,len,d,q⟩

theorem band (w : WindowStamp) (h : w.interval ≠ none) : (Plan.window w).fixedExterior := by
  refine ⟨w.start reference,rfl,fun z t a ha => ?_⟩
  change some (w.start z) = some a at ha
  rw [← Option.some.inj ha]
  obtain ⟨B,hB⟩ := w.agrees h z reference
  exact ⟨B.toNat,fun x y out => hB x y (by omega)⟩

end PatternWithin

open Detector

private theorem direct_pair {n : Nat} (hn : n ∈ extra) :
    let Q := fun e : Plan => n ∈ Counts.bandStarts → e.fixedExterior
    PatternWithin 11 Q (Rule.ofNat n) ∧ PatternWithin 11 Q (Rule.ofNat n).exch := by
  dsimp only
  obtain ⟨w,read,band⟩ := Occurrence.Sparse.catalogue hn
  exact ⟨.direct read (fun m => PatternWithin.band w (band m)),
    .direct read.exchange (fun m => PatternWithin.band w.flip (band m))⟩

/-- The direct family alone needs at most eleven specified sites. -/
theorem sparse_direct_bound : BoundFor (PatternWithin 11 (fun _ => True)) extra 296 572 := by
  obtain ⟨_,cl,dist,_,len,nodup,_⟩ := rule54_bound
  apply BoundFor.sublist (by intro n hn; simp [allRules,hn]) ⟨cl,dist,len,nodup⟩
  intro n hn
  obtain ⟨a,b⟩ := direct_pair hn
  exact ⟨a.weaken (by decide) (fun _ _ => trivial), b.weaken (by decide) (fun _ _ => trivial)⟩

/-- The implication keeps the two obligations on a common witness.
In particular there is no second encoding when we restrict to the 82. -/
private theorem sparse_pair {n : Nat} (hn : n ∈ allRules) :
    let Q := fun e : Plan => n ∈ Counts.bandStarts → e.fixedExterior
    PatternWithin 12 Q (Rule.ofNat n) ∧ PatternWithin 12 Q (Rule.ofNat n).exch := by
  dsimp only
  have lift {r : Rule} {k : Nat} (h : PatternWithin k Plan.fixedExterior r) (hk : k ≤ 12) :
      PatternWithin 12 (fun e => n ∈ Counts.bandStarts → e.fixedExterior) r :=
    h.weaken hk fun _ p _ => p
  simp only [allRules,List.mem_append] at hn
  rcases hn with (h | h) | h
  · obtain ⟨a,b⟩ := thirteen_universal_classes n h
    exact ⟨lift (.intrinsic a) (by decide),lift (.intrinsic b) (by decide)⟩
  · obtain ⟨a,b⟩ := direct_pair h
    exact ⟨a.weaken (by decide) (fun _ q => q), b.weaken (by decide) (fun _ q => q)⟩
  · obtain ⟨a,b⟩ := CircuitOccurrence.catalogue h
    exact ⟨lift (.circuit a) (by decide),lift (.circuit b) (by decide)⟩

/-- Theorem K, including all exchanges and no external compiler premise. -/
theorem sparse_bound : BoundFor (PatternWithin 12 (fun _ => True)) allRules 335 650 := by
  apply BoundFor.all
  intro n hn
  obtain ⟨a,b⟩ := sparse_pair hn
  exact ⟨a.weaken (by decide) (fun _ _ => trivial), b.weaken (by decide) (fun _ _ => trivial)⟩

/-- Every translate and elementary time is allowed on these finite changes. -/
theorem sparse_finite_bound :
    BoundFor (PatternWithin 12 Plan.fixedExterior) Counts.bandStarts 82 152 := by
  obtain ⟨_,_,_,len,num,nodup,unique,subset,_⟩ := Counts.band_count
  apply BoundFor.sublist subset ⟨len,nodup,num,unique⟩
  intro n hn
  obtain ⟨a,b⟩ := sparse_pair (subset n hn)
  exact ⟨a.weaken (by decide) (fun _ h => h hn),b.weaken (by decide) (fun _ h => h hn)⟩

end CA.Weak
