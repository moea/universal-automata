import PlanarLogspace

/-! Count distinct sparse coordinates before instantiating the row
printer. The grid, sparse observer and square use a common stamp.
The exact sizes refer to the chosen witnesses, with no minimality claim. -/
namespace CA.Weak.Literal
open Detector Detector.Unrestricted

/-- Apply the distinctness proof for arbitrary offsets to the eight
sites of the Rule 54 detector. -/
theorem chart_distinct {r : Rule} (c : CircuitOccurrence.Chart)
    (width : 0 < c.W) (unique : (c.guards.map fun g => (g.1,g.2.1)).Nodup)
    (bounds : ∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H) :
    ∃ l : List (Int × Int × Bool), l.length = Short.probes.length + c.guards.length ∧
      (l.map fun p => (p.1,p.2.1)).Nodup ∧
      ∀ u, c.hit r u ↔ ∃ (t : Nat) (X Y : Int), ∀ p ∈ l,
        iter r.ca.step t u (X+p.1) (Y+p.2.1) = p.2.2 :=
  ⟨c.probes Short.probes,c.probes_length _,
   c.probes_nodup width ⟨bounds,unique⟩ _ Short.size.2.1,c.short_iff_probes r⟩

/-- One stamp and three tests for each direct or circuit implementation.
The compact row and the square both use the original program marker. -/
structure RowWitness (r : Rule) (k : Nat) (fixed : Prop) where
  stamp : WindowStamp
  grid : Test
  sparse : List (Int × Int × Bool)
  mode : Occurrence.Sparse.Repeats stamp ∨ PlanarRows.Exterior stamp.paint
  exterior : fixed → PlanarRows.Exterior stamp.paint
  three : grid.Three
  count : sparse.length = k
  distinct : (sparse.map fun p => (p.1,p.2.1)).Nodup
  square : SquareReads Compact.Detector.Unrestricted.word r stamp.paint
  reads : PlanarRows.Reads r stamp grid sparse

namespace RowWitness
variable {r : Rule} {k m : Nat} {fixed : Prop}

private theorem exterior_flip {w : WindowStamp} (h : PlanarRows.Exterior w.paint) :
    PlanarRows.Exterior w.flip.paint := by
  obtain ⟨lo,hi,e⟩ := h
  refine ⟨lo,hi,fun a b x y hy => ?_⟩
  rw [WindowStamp.flip_paint,WindowStamp.flip_paint]
  exact congrArg Bool.not (e a b x y hy)

/-- Exchanging colours leaves the offset list unchanged. -/
def flip (u : RowWitness r k fixed) : RowWitness r.exch k fixed := by
  refine ⟨u.stamp.flip,u.grid.flip,_,?_,fun f => exterior_flip (u.exterior f),
    u.three,?_,?_,?_,u.reads.flip⟩
  · rcases u.mode with ⟨none,h,hp,eq⟩|out
    · exact .inl ⟨none,h,hp,fun a x y => by simp only [WindowStamp.flip_paint,neg,eq]⟩
    · exact .inr (exterior_flip out)
  · simpa only [List.length_map] using u.count
  · simpa only [List.map_map,Function.comp_def] using u.distinct
  · obtain ⟨N,H,hN,test⟩ := u.square
    refine ⟨N,neg H,hN,fun a P z d => ?_⟩
    have cancel (a b : Bool) : (!a) = (!b) ↔ a = b := by cases a <;> cases b <;> decide
    simpa only [SquareHit,WindowStamp.flip_paint,Rule.iter_exch,neg,cancel] using
      test a P z d

theorem direct (h : m ∈ extra) :
    ∃ k, (m,k) ∈ ObserverCounts.sizes ∧
      Nonempty (RowWitness (Rule.ofNat m) k (m ∈ Counts.bandStarts)) := by
  have layout :
      ∃ (w : WindowStamp) (j : Nat), (m,j) ∈ Occurrence.Sparse.sizes ∧
        (Occurrence.Sparse.Repeats w ∨ PlanarRows.Exterior w.paint) ∧
        (m ∈ Counts.bandStarts → PlanarRows.Exterior w.paint) ∧
        PlanarRows.GridRead (Rule.ofNat m) w.paint ∧
        Occurrence.Sparse.RowReadsAt (Rule.ofNat m) w.paint j ∧
        SquareReads Compact.Detector.Unrestricted.word (Rule.ofNat m) w.paint := by
    by_cases hb : m ∈ Counts.bandStarts
    · obtain ⟨w,j,mem,grid,obs,sq,eq⟩ :=
        Occurrence.Sparse.catalogueRowsSquare _ Compact.Alignment.valid h
      have out : PlanarRows.Exterior w.paint := by
        obtain ⟨⟨lo,hi⟩,e⟩ := Option.ne_none_iff_exists'.mp (eq.mp hb)
        refine ⟨lo,hi,fun a b x y hy => ?_⟩
        simp only [WindowStamp.paint,e,Band.splice,if_neg (show ¬(lo ≤ y ∧ y ≤ hi) by omega)]
      exact ⟨w,j,mem,.inr out,fun _ => out,grid,obs,sq⟩
    · obtain ⟨w,j,mem,rep,grid,obs,sq⟩ :=
        Occurrence.Sparse.periodicRowsSquare _ Compact.Alignment.valid h hb
      exact ⟨w,j,mem,.inl rep,fun f => False.elim (hb f),grid,obs,sq⟩
  obtain ⟨w,j,mem,mode,out,⟨t,three,grid⟩,⟨l,len,distinct,obs⟩,sq⟩ := layout
  exact ⟨j,List.mem_append_left _ (List.mem_append_right _ mem),
    ⟨⟨w,t,l,mode,out,three,len,distinct,sq,
      fun a P z => ⟨z.grid.trans (grid a),obs a P z.sparse⟩⟩⟩⟩

theorem circuit (h : m ∈ rulesD) :
    Nonempty (RowWitness (Rule.ofNat m) (CircuitOccurrence.probeBudget m) fixed) := by
  obtain ⟨s,c,width,unique,bounds,_,budget,_,out,⟨t,three,grid⟩,sq,obs⟩ :=
    CircuitOccurrence.catalogueRowsSquareDistinct _ Compact.Alignment.valid h
  obtain ⟨l,len,distinct,e⟩ := chart_distinct (r:=Rule.ofNat m) c width unique bounds
  refine ⟨⟨⟨s,none⟩,t,l,.inr out,fun _ => out,three,len.trans budget,distinct,sq,
    fun a P z => ⟨z.grid.trans (grid a),?_⟩⟩⟩
  exact (Occurrence.Sparse.shortReady z.sparse).trans ((obs a).trans (e _))

end RowWitness

end CA.Weak.Literal
