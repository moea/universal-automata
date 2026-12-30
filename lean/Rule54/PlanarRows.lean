import SparseCatalogue
import CircuitSquare

/-! A single finite table and a common start for the grid, sparse and filled observers.
All witnesses precede the source row. In the band and circuit classes
the only dependence on that row lies in a fixed horizontal strip. -/
namespace CA.Weak.PlanarRows

open Detector

def Reads (r : Rule) (w : WindowStamp) (t : Test) (l : List (Int × Int × Bool)) : Prop :=
  ∀ (a : Rule54.Row) (P : Prop), PlanarSource.Correct a P →
    let c := w.paint a
    (P ↔ t.onGrid r c) ∧ (P ↔ ∃ (u : Nat) (x y : Int), ∀ p ∈ l,
      iter r.ca.step u c (x+p.1) (y+p.2.1) = p.2.2)

private theorem exterior_flip {w : WindowStamp} (h : Exterior w.paint) :
    Exterior w.flip.paint := by
  obtain ⟨lo,hi,e⟩ := h
  refine ⟨lo,hi,fun a b x y hy => ?_⟩
  rw [WindowStamp.flip_paint,WindowStamp.flip_paint]
  exact congrArg Bool.not (e a b x y hy)

private theorem neg_eq (a b : Bool) : (!a) = (!b) ↔ a = b := by cases a <;> cases b <;> decide

private theorem Reads.flip {r : Rule} {w : WindowStamp} {t : Test}
    {l : List (Int × Int × Bool)} (hit : Reads r w t l) :
    Reads r.exch w.flip t.flip (l.map (fun p => (p.1,p.2.1,!p.2.2))) := by
  intro a P ok
  simpa only [Test.onGrid,Test.flip,WindowStamp.flip_paint,List.forall_mem_map,
    Rule.iter_exch,neg,neg_eq] using hit a P ok

def Both (r : Rule) (k : Nat) (fixed : Prop) : Prop :=
  ∃ (w : WindowStamp) (t : Test) (l : List (Int × Int × Bool)),
    t.Three ∧ 0 < l.length ∧ l.length ≤ k ∧ (fixed → Exterior w.paint) ∧
    Reads r w t l

theorem Both.exchange {r : Rule} {k : Nat} {fixed : Prop} (h : Both r k fixed) :
    Both r.exch k fixed := by
  obtain ⟨w,t,l,three,pos,bound,out,hit⟩ := h
  exact ⟨w.flip,t.flip,_,three,by simpa using pos,by simpa using bound,
    fun f => exterior_flip (out f),hit.flip⟩

def Filled (v : Rule54.Row) (r : Rule) (k : Nat) (fixed : Prop) : Prop :=
  ∃ (w : WindowStamp) (t : Test) (l : List (Int × Int × Bool)),
    t.Three ∧ 0 < l.length ∧ l.length = k ∧ (fixed → Exterior w.paint) ∧
    SquareReads v r w.paint ∧
    Reads r w t l

theorem Filled.exchange {v : Rule54.Row} {r : Rule} {k : Nat} {fixed : Prop} (h : Filled v r k fixed) :
    Filled v r.exch k fixed := by
  obtain ⟨w,t,l,three,pos,bound,out,⟨N,H,hN,read⟩,hit⟩ := h
  refine ⟨w.flip,t.flip,_,three,by simpa using pos,by simpa using bound,
    (fun f => exterior_flip (out f)),⟨N,neg H,hN,?_⟩,hit.flip⟩
  intro a P ready display
  simpa only [SquareHit,WindowStamp.flip_paint,Rule.iter_exch,neg,neg_eq] using
    read a P ready display

theorem Filled.both {v : Rule54.Row} {r : Rule} {k : Nat} {fixed : Prop}
    (h : Filled v r k fixed) {m : Nat} (le : k ≤ m) : Both r m fixed := by
  obtain ⟨w,t,l,three,pos,len,out,_,obs⟩ := h
  exact ⟨w,t,l,three,pos,by omega,out,obs⟩

private theorem band_exterior (w : WindowStamp) (h : w.interval ≠ none) :
    Exterior w.paint := by
  obtain ⟨⟨lo,hi⟩,e⟩ := Option.ne_none_iff_exists'.mp h
  refine ⟨lo,hi,fun a b x y out => ?_⟩
  simp only [WindowStamp.paint,e,Band.splice,if_neg (show ¬(lo ≤ y ∧ y ≤ hi) by omega)]

/-- The 296 direct classes include the 43 single bands. -/
theorem direct_filled (v : Rule54.Row) (hv : PlanarSource.Valid v) {n : Nat} (hn : n ∈ extra) :
    ∃ k, (n,k) ∈ Occurrence.Sparse.sizes ∧
      Filled v (Rule.ofNat n) k (n ∈ Counts.bandStarts) ∧
      Filled v (Rule.ofNat n).exch k (n ∈ Counts.bandStarts) := by
  obtain ⟨w,k,mem,⟨t,three,grid⟩,⟨l,len,_,obs⟩,sq,eq⟩ :=
    Occurrence.Sparse.catalogueRowsSquare v hv hn
  suffices h : Filled v (Rule.ofNat n) k (n ∈ Counts.bandStarts) from ⟨k,mem,h,h.exchange⟩
  obtain ⟨_,lo,_⟩ := Occurrence.Sparse.histogram.2.2.1 _ mem
  exact ⟨w,t,l,three,by omega,len,(fun h => band_exterior w (eq.mp h)),sq,
    fun a P H => ⟨H.grid.trans (grid a),obs a P H.sparse⟩⟩

/-- Rule 81 and the 25 towers all have a fixed exterior. -/
theorem circuits_filled (v : Rule54.Row) (hv : PlanarSource.Valid v) {n : Nat} (hn : n ∈ rulesD) :
    let k := CircuitOccurrence.probeBudget n
    Filled v (Rule.ofNat n) k True ∧ Filled v (Rule.ofNat n).exch k True := by
  suffices h : Filled v (Rule.ofNat n) (CircuitOccurrence.probeBudget n) True from ⟨h,h.exchange⟩
  obtain ⟨s,c,_,budget,_,out,⟨t,three,grid⟩,sq,obs⟩ :=
    CircuitOccurrence.catalogueRowsSquareAt v hv hn
  obtain ⟨l,len,e⟩ := Observes.chart_list_exact (r:=Rule.ofNat n) c
  have pos : 0 < l.length := by rw [len,Unrestricted.Short.size.1]; omega
  refine ⟨⟨s,none⟩,t,l,three,pos,len.trans budget,(fun _ => out),sq,fun a P H => ⟨H.grid.trans (grid a),?_⟩⟩
  exact (Occurrence.Sparse.shortReady H.sparse).trans ((obs a).trans (e _))

theorem direct {n : Nat} (hn : n ∈ extra) :
    Both (Rule.ofNat n) 11 (n ∈ Counts.bandStarts) ∧
    Both (Rule.ofNat n).exch 11 (n ∈ Counts.bandStarts) := by
  obtain ⟨k,mem,a,b⟩ := direct_filled Unrestricted.word Occurrence.Sparse.word_bit hn
  have le : k ≤ 11 := (Occurrence.Sparse.histogram.2.2.1 _ mem).2.2
  exact ⟨a.both le,b.both le⟩

theorem circuits {n : Nat} (hn : n ∈ rulesD) :
    Both (Rule.ofNat n) 12 True ∧ Both (Rule.ofNat n).exch 12 True := by
  obtain ⟨a,b⟩ := circuits_filled Unrestricted.word Occurrence.Sparse.word_bit hn
  have le : CircuitOccurrence.probeBudget n ≤ 12 := by
    unfold CircuitOccurrence.probeBudget
    split <;> decide
  exact ⟨a.both le,b.both le⟩

/-- Count the classes and numbered rules with a fixed exterior in the
two families. The direct bands include self-exchanged rules. -/
theorem exteriorCounts :
    let bands := extra.filter Counts.bandStarts.contains
    bands.length = 43 ∧ (withExchanges bands).length = 74 ∧
      rulesD.length = 26 ∧ (withExchanges rulesD).length = 52 := by decide +kernel

end CA.Weak.PlanarRows
