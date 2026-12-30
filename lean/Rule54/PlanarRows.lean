import SparseCatalogue
import UnrestrictedCensus

/-! A single finite table and a common start for the two observers.
All witnesses precede the source row. In the band and circuit classes
the only dependence on that row lies in a fixed horizontal strip. -/
namespace CA.Weak.PlanarRows

open Detector

def Both (r : Rule) (k : Nat) (fixed : Prop) : Prop :=
  ∃ (w : WindowStamp) (t : Test) (l : List (Int × Int × Bool)),
    t.Three ∧ 0 < l.length ∧ l.length ≤ k ∧ (fixed → Exterior w.paint) ∧
    ∀ (a : Rule54.Row) (P : Prop), PlanarSource.Correct a P →
      let c := w.paint a
      (P ↔ t.onGrid r c) ∧ (P ↔ ∃ (u : Nat) (x y : Int), ∀ p ∈ l,
        iter r.ca.step u c (x+p.1) (y+p.2.1) = p.2.2)

theorem Both.exchange {r : Rule} {k : Nat} {fixed : Prop} (h : Both r k fixed) :
    Both r.exch k fixed := by
  obtain ⟨w,t,l,three,pos,bound,out,hit⟩ := h
  refine ⟨w.flip,t.flip,l.map (fun p => (p.1,p.2.1,!p.2.2)),three,
    by simpa using pos,by simpa using bound,?_,?_⟩
  · intro f
    obtain ⟨lo,hi,e⟩ := out f
    refine ⟨lo,hi,fun a b x y hy => ?_⟩
    rw [WindowStamp.flip_paint,WindowStamp.flip_paint]
    exact congrArg Bool.not (e a b x y hy)
  intro a P H
  have flip (b d : Bool) : (!b) = (!d) ↔ b = d := by cases b <;> cases d <;> decide
  simpa only [Test.onGrid,Test.flip,WindowStamp.flip_paint,List.forall_mem_map,
    Rule.iter_exch,neg,flip] using hit a P H

private theorem band_exterior (w : WindowStamp) (h : w.interval ≠ none) :
    Exterior w.paint := by
  obtain ⟨⟨lo,hi⟩,e⟩ := Option.ne_none_iff_exists'.mp h
  refine ⟨lo,hi,fun a b x y out => ?_⟩
  simp only [WindowStamp.paint,e,Band.splice,if_neg (show ¬(lo ≤ y ∧ y ≤ hi) by omega)]

/-- The 296 direct classes include the 43 single bands. -/
theorem direct {n : Nat} (hn : n ∈ extra) :
    Both (Rule.ofNat n) 11 (n ∈ Counts.bandStarts) ∧
    Both (Rule.ofNat n).exch 11 (n ∈ Counts.bandStarts) := by
  suffices h : Both (Rule.ofNat n) 11 (n ∈ Counts.bandStarts) from ⟨h,h.exchange⟩
  obtain ⟨w,k,mem,⟨t,three,grid⟩,⟨l,len,_,obs⟩,eq⟩ :=
    Occurrence.Sparse.catalogueRows hn
  obtain ⟨_,lo,hi⟩ := Occurrence.Sparse.histogram.2.2.1 _ mem
  exact ⟨w,t,l,three,by omega,by omega,fun h => band_exterior w (eq.mp h),
    fun a P H => ⟨H.grid.trans (grid a),obs a P H.sparse⟩⟩

/-- Rule 81 and the 25 towers all have a fixed exterior. -/
theorem circuits {n : Nat} (hn : n ∈ rulesD) :
    Both (Rule.ofNat n) 12 True ∧ Both (Rule.ofNat n).exch 12 True := by
  suffices h : Both (Rule.ofNat n) 12 True from ⟨h,h.exchange⟩
  obtain ⟨s,c,bound,_,out,⟨t,three,grid⟩,obs⟩ := CircuitOccurrence.catalogueRows hn
  obtain ⟨l,pos,len,e⟩ := Observes.chart_list (r:=Rule.ofNat n) bound
  refine ⟨⟨s,none⟩,t,l,three,pos,len,fun _ => out,fun a P H => ⟨H.grid.trans (grid a),?_⟩⟩
  exact (Occurrence.Sparse.shortReady H.sparse).trans ((obs a).trans (e _))

/-- Count the classes and numbered rules with a fixed exterior in the
two families. The direct bands include self-exchanged rules. -/
theorem exteriorCounts :
    let bands := extra.filter Counts.bandStarts.contains
    bands.length = 43 ∧ (withExchanges bands).length = 74 ∧
      rulesD.length = 26 ∧ (withExchanges rulesD).length = 52 := by decide +kernel

end CA.Weak.PlanarRows
