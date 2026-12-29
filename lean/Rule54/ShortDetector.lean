import ShortFlights
import ShortTables
import Unrestricted

/-! Eight probes on the original compiler row. No restrictions on elementary
times, packet alignment, spatial translations or the source machine. -/
namespace Detector.Unrestricted.Short
open Rule54 Rule54Lean Manifest Program U15Universal SourceMachine

/-- The station is near a slot and the train is in the gap immediately
to its east. Train-end residues and the type of the slot together force
the exact elementary phase and the first unused subtractor. -/
private theorem full {u : List Bool} {x : BRow} {a X : Int} {s : Nat}
    (small : s < 4) (bg : quiet x 4096) (data : bank.incoming u x a)
    (hit : Hit (steps s (ungroup (fly x a (B 1250)))) X) :
    ∃ n, signal (Bank.pop u n) := by
  have len : (B 1250).length ≤ 9997 := Nat.le_of_eq (train_shape 1249).1
  obtain ⟨_,l,r,k,kl,ku⟩ := flight small bg len hit
  have residue := train small l r (isolate_train small bg kl ku hit.train)
  obtain ⟨n,L,R,one,c,lo,hi,⟨slots,rfl,g,intact⟩,rec⟩ := data
  have bounds : L ≤ k ∧ k < R := by
    simp only [origin,Layout.P,gap] at kl ku l r lo hi
    omega
  have alternatives : slots k = subtractor 3 ∨ slots k = [] ∨
      ∃ m, slots k = Checkpoint.markWord m := by
    rcases show L=k ∨ L<k by omega with e|lt
    · exact .inl (e ▸ intact.2.1)
    · exact .inr (intact.2.2 k lt bounds.2)
  obtain ⟨xl,xu,localHit⟩ := isolate_station small g kl ku r hit.front
  obtain ⟨s0,aligned,w⟩ := station_unique small (by omega) alternatives xl xu localHit
  have left : L = k := by
    apply Classical.byContradiction
    intro ne
    have first : Grid.row slots (origin k) = 12 := by
      rw [site slots g (k:=k) (by omega) (by omega),Int.sub_self,w]
      rfl
    rcases rec.2 k (by omega) bounds.2 with e|e
    · exact absurd (first.symm.trans e) (show (12 : Nibble) ≠ 13 by decide)
    · exact absurd (first.symm.trans e) (show (12 : Nibble) ≠ 15 by decide)
  subst k
  have mark := hit.marker
  rw [s0,steps,show X = 4*origin L by omega,ungroup,
    show (4*origin L-4*reach+9)/4 = origin L-reach+2 by omega,
    show (4*origin L-4*reach+9)%4 = 1 by omega] at mark
  rw [fly,if_neg (by unfold reach Layout.P gap at *; omega)] at mark
  have j := intact.1 (L-106009) (by omega)
  rw [Grid.row,show (origin L-reach+2)/Grid.P=L-106009 by
        simp only [origin,reach,Grid.P,Layout.P]; omega,
      show (origin L-reach+2)%Grid.P=2 by simp only [origin,reach,Grid.P,Layout.P]; omega,j] at mark
  exact ⟨n,(FreePhase.marker c).mp mark,one⟩

theorem sound {u : List Bool} (g : bank.Geometry u) {t : Nat} {X : Int}
    (h : Hit (steps t (Layout.bit bank.cycle u)) X) : ∃ n, signal (Bank.pop u n) := by
  let k := t / 4
  let s := t % 4
  have ht : t = 4*k+s := by dsimp [k,s]; omega
  have small : s < 4 := by dsimp [s]; omega
  have e : steps t (Layout.bit bank.cycle u) = steps s (ungroup (bank.orbit u k)) := by
    rw [ht, steps_add, Layout.bit, steps_ungroup]
    rfl
  rw [e] at h
  have cover := g.cover k
  generalize bank.orbit u k = x at h cover
  cases cover with
  | localStep bg nt => exact (no_collision small bg nt h).elim
  | eastward bg len =>
    have bad := (flight small bg (by omega) h).1
    omega
  | short bg len =>
    have bad := (flight small bg (by omega) h).1
    omega
  | full bg data => exact full small bg data h


/-- Eight specified sites, with the same left and right extremes as
the original 19-point pattern. -/
def probes : List (Int × Bool) :=
  [(lo,false),(0,true),(12,false),(43,false),(4*gap-4,true),
   (4*gap,false),(4*gap+39984-7,true),(4*gap+39984+1,false)]

theorem size : probes.length = 8 ∧ (probes.map Prod.fst).Nodup ∧
    ∀ p ∈ probes, lo ≤ p.1 ∧ p.1 ≤ hi := by decide +kernel

theorem hit_iff {r : Row} {X : Int} :
    Hit r X ↔ ∀ p ∈ probes, r (X+p.1) = p.2 := by
  simp only [probes,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true,lo,Int.add_zero,
    show X+(-4*reach+9) = X-4*reach+9 by omega,
    show X+(4*gap-4) = X+4*gap-4 by omega,
    show X+(4*gap+39984-7) = X+4*gap+39984-7 by omega,
    show X+(4*gap+39984+1) = X+4*gap+39984+1 by omega]
  exact ⟨fun h => ⟨h.marker,h.front.1,h.front.2.1,h.front.2.2,h.train⟩,
    fun h => ⟨h.1,⟨h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩⟩

theorem supported : ∀ p ∈ probes, word p.1 = p.2 := by
  simp only [probes,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨word_match.phase,short_bits⟩

theorem complete {u : List Bool} (g : bank.Geometry u) (hit : ∃ i, signal (Bank.pop u i)) :
    ∃ (t : Nat) (X : Int), Hit (steps (4*t) (Layout.bit bank.cycle u)) (4*X) := by
  obtain ⟨t,X,h⟩ := Unrestricted.complete g hit
  refine ⟨t,X,hit_iff.mpr ?_⟩
  intro p hp
  obtain ⟨l,u⟩ := size.2.2 p hp
  exact (h p.1 (by omega) (by omega)).trans (supported p hp)

/-- The elementary time and the origin of the pattern are both unrestricted. -/
theorem eight {n : Nat} (M : Tag.Machine (Fin n)) (z : Fin n × Tape) :
    (∃ k, Tag.StopsIn (sourceStep M) k z) ↔
    ∃ (t : Nat) (X : Int), ∀ p ∈ probes,
      steps t (Stations.bit 0 (UniversalCheckpoint.initialTape M z)) (X+p.1) = p.2 := by
  rw [halting_iff, Stations.bit, ←compiled, ←same_cycle]
  constructor
  · intro h
    obtain ⟨t,X,e⟩ := complete (full_geometry M z) h
    exact ⟨4*t,4*X,hit_iff.mp e⟩
  · rintro ⟨t,X,h⟩
    exact sound (full_geometry M z) (hit_iff.mpr h)

end Detector.Unrestricted.Short
