import Orders

/-! For each finite binary TM and input, close all register delays and
bank write streams and characterize every visit to the halt output. -/
namespace CA.Board.Program
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller CA.Echo
variable (P : Program)

theorem earlier_hit (n : Nat) (off : running P.x n=false) : ∃ k, P.hit k := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases prev : running P.x n with
    | false => exact ih prev
    | true =>
      refine ⟨n,prev,?_⟩
      cases f : advance (frame P.x n) with
      | none => rfl
      | some y => simp [running,prev,f] at off

theorem detects (size : P.Size) (rows : P.rows=written P.x) :
    (∃ k, StopsIn advance k P.x) ↔ ∃ q, out_halt (E P q)=true := by
  rw [halts]
  constructor
  · rintro ⟨n,h⟩
    have k : ∃ i, P.hit i := by
      cases run : running P.x n with
      | false => exact P.earlier_hit n run
      | true => exact ⟨n,run,h⟩
    obtain ⟨i,hit⟩ := k
    exact ⟨_,(P.valid size rows i).fires.mpr hit⟩
  rintro ⟨q,h⟩
  by_cases early : q<P.checkAt 0
  · rw [(P.launch.2 q early).1] at h; contradiction
  obtain ⟨n,i,rfl,hi⟩ := P.cover q (by omega)
  refine ⟨n,?_⟩
  by_cases first : i=0
  · rw [first,Nat.add_zero] at h
    exact ((P.valid size rows n).fires.mp h).2
  have off := (P.clear n (P.checkAt n+i) (by omega) (by omega)).2
  simp [out_halt,node_halt,node_edge,off] at h

def prepare (a : Port.Setup) {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) : Program where
  x := Stream15.input M z
  pos := Loader.width_pos M z
  m := Hardware.delay (Stream15.input M z).row.length
  even := by unfold Hardware.delay; omega
  z := a
  rows := written (Stream15.input M z)

theorem consistent (a : Port.Setup) {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    let p := prepare a M z
    ∀ c j, c=1 ∨ c=2 →
      p.issued c j = Port.writes p.m 6 p.x.row.length c (track (project j) p.rows) := by
  intro p c j hc
  exact p.write_stream c j hc rfl (p.later (Hardware.delay_ok _) rfl c j hc)

theorem reduction (a : Port.Setup) {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape) :
    (∃ k, StopsIn (U15Universal.sourceStep M) k z) ↔
      ∃ q, out_halt (E (prepare a M z) q)=true := by
  rw [universal]
  exact (prepare a M z).detects (Hardware.delay_ok _) rfl

#print axioms reduction
#print axioms consistent
end CA.Board.Program
