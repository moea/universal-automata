/-
Halting and one room.

Universal.ShowmanPatterns hides halting from every finite set of patterns by a
gallery of many rooms. If the family of rows may also contain the successors of
the starts under turn, one fixed room is enough, and infinite sets of patterns
are excluded as well. The room lies to the west of site 0 and shows a run of M
that halts. For an input x let

  row 0 = (the run on x, the room),   row 1 = turn (row 0) = (the room, the run on x).

One state of the source occurs in the orbit of row 0 exactly if M halts on x,
and always in that of row 1. An encoding that comes from a simulation of turn
puts the orbit of row 1 into that of row 0, so that the obstruction applies.
-/
import Universal.ShowmanPatterns
namespace CA.Showman
open CA.Transfer

variable {β Γ Q : Type}

/-- Translates of a track evolve as translates. -/
theorem st_shift (M : Machine Γ Q) (v : Int) (i : Nat) (a : Track Γ Q) (z : Int) :
    iter M.st i (fun x => a (x+v)) z = iter M.st i a (z+v) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    have one : M.st (fun x => a (x+v)) = fun x => M.st a (x+v) := by
      funext x
      show M.next (a (x-1+v)) (a (x+v)) (a (x+1+v)) = M.next (a (x+v-1)) (a (x+v)) (a (x+v+1))
      rw [show x - 1 + v = x + v - 1 by omega, show x + 1 + v = x + v + 1 by omega]
    show iter M.st i (M.st fun x => a (x+v)) z = iter M.st i (M.st a) (z+v)
    rw [one]
    exact ih (M.st a)

/-- One room to the west of site 0, with the start of M on y and s + 1 further
free cells. Its second wall is at site -1. -/
def Machine.side (M : Machine Γ Q) (y : List Γ) (s : Nat) : Track Γ Q :=
  fun z => M.room (fun _ => y) s (z + (edge (fun _ => y) s + 1))

theorem side_out (M : Machine Γ Q) (y : List Γ) (s i : Nat) {z : Int}
    (h : z < -((y.length:Int) + s + 3) ∨ 0 ≤ z) : iter M.st i (M.side y s) z = M.empty := by
  unfold Machine.side
  rw [st_shift]
  have wall : edge (fun _ : Nat => y) s = (y.length:Int) + s + 2 := rfl
  exact room_still M s i (by omega)

/-- If M halts on y and the room is long enough, the halting symbol appears in it. -/
theorem side_halts (M : Machine Γ Q) {y : List Γ} (h : M.Halts y) :
    ∃ (s i : Nat) (z : Int), z < 0 ∧ iter M.st i (M.side y s) z = .halted := by
  obtain ⟨i, z, pos, h⟩ := halted_of_halts M h
  have room : z + i < edge (fun _ : Nat => y) (z + i).toNat := by unfold edge; omega
  refine ⟨(z + i).toNat, i, z - (edge (fun _ => y) (z + i).toNat + 1), by omega, ?_⟩
  unfold Machine.side
  rw [st_shift, Int.sub_add_cancel, ← own_room M (x := y) rfl i room]
  exact h

/-- The track of an input is blank outside a finite interval. -/
theorem own_finite (M : Machine Γ Q) (x : List Γ) {z : Int} (h : z < 0 ∨ (x.length:Int) + 1 < z) :
    M.own x z = M.empty := by
  have := opening_finite M (word := fun _ => x) 0 x (z := z) (by simpa using h)
  exact congrArg Prod.fst this

/-- The two rows of an input: the run on x beside the track b, and its
successor under turn. -/
def Machine.rows (M : Machine Γ Q) (b : Track Γ Q) (x : List Γ) : Bool → Int → Pair Γ Q
  | false => pair (M.own x) b
  | true => (near M.turn).step (pair (M.own x) b)

/-- **A halting test that depends on the encoding.** Let M halt on some input y.
There is a track b, blank outside a finite interval to the west of site 0, such
that the two rows of every input are blank outside a finite interval, M.sign
occurs in the orbit of the first exactly if M halts on x, and it occurs in the
orbit of the second for every x. These rows and the source near M.both do not
depend on the host. For every intrinsically universal planar automaton F:

* under the encoding of rows of `transfer_pattern`, one pattern on four cells
  transfers M.sign from all rows, in particular from these;
* F block-simulates lines M.both with a code φ for which, if M does not halt on
  x, no set P of patterns, finite or infinite, serves the two rows of x. -/
theorem halting_hidden (M : Machine Γ Q) (c : Coded Γ) (d : Coded Q) {y : List Γ}
    (halts : M.Halts y) :
    ∃ b : Track Γ Q,
      (∀ x, ∃ s : Nat, ∀ e z, z < -(s:Int) ∨ (s:Int) < z → M.rows b x e z = M.ground) ∧
      (∀ x, SourceOccurs (near M.both).step (Present [(0, M.sign)]) (M.rows b x false) ↔ M.Halts x) ∧
      (∀ x, SourceOccurs (near M.both).step (Present [(0, M.sign)]) (M.rows b x true)) ∧
      ∀ {β : Type} (F : Automaton β), IntrinsicallyUniversal F →
        (∃ (w : Int) (g m : Nat) (ψ : Pair Γ Q → Int → Int → β) (τ : Int → Int → β) (p q : β),
          0 < w ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ BlockInjective w ψ ∧
          (∀ (r : Int → Pair Γ Q) (k : Nat) (x i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
            iter F.step (g*k) (plane w ψ τ r) (w*x+i) j
              = ψ (iter (near M.both).step k r x) i j) ∧
          TransfersUnder F (plane w ψ τ) (near M.both).step (Present [(0, M.sign)])
            (· = stamps (w*m) p q)) ∧
        (∃ (w : Int) (g : Nat) (φ : Pair Γ Q → Int → Int → β),
          0 < w ∧ 0 < g ∧ BlockInjective w φ ∧
          (∀ a, iter F.step g (enc w φ a) = enc w φ ((lines M.both).step a)) ∧
          ∀ x, ¬M.Halts x → ∀ P : Pattern β → Prop, ¬∀ e,
            (SourceOccurs (near M.both).step (Present [(0, M.sign)]) (M.rows b x e) ↔
              HostOccurs F P (enc w φ (onLines (· == 0) M.ground (M.rows b x e))))) := by
  obtain ⟨s, i, z, neg, shown⟩ := side_halts M halts
  have first : ∀ x, SourceOccurs (near M.both).step (Present [(0, M.sign)])
      (M.rows (M.side y s) x false) ↔ M.Halts x := by
    intro x
    constructor
    · rintro ⟨k, v, h⟩
      have h := h _ List.mem_cons_self
      rw [Machine.rows, both_orbit] at h
      exact halts_of_halted M k (congrArg Prod.fst h)
    · intro h
      obtain ⟨k, v, pos, h⟩ := halted_of_halts M h
      refine ⟨k, v, fun p hp => ?_⟩
      rw [List.mem_singleton.mp hp, Machine.rows, both_orbit]
      show (iter M.st k (M.own x) (v+0), iter M.st k (M.side y s) (v+0)) = _
      rw [Int.add_zero, side_out M y s k (by omega)]
      exact congrArg (·, M.empty) h
  have second : ∀ x, SourceOccurs (near M.both).step (Present [(0, M.sign)])
      (M.rows (M.side y s) x true) := by
    intro x
    refine ⟨i, z, fun p hp => ?_⟩
    rw [List.mem_singleton.mp hp, Machine.rows, turn_pair, both_orbit]
    show (iter M.st i (M.side y s) (z+0), iter M.st (i+1) (M.own x) (z+0)) = _
    rw [Int.add_zero, own_west M x (i+1) neg]
    exact congrArg (·, M.empty) shown
  refine ⟨M.side y s, fun x => ⟨y.length + s + x.length + 3, fun e v h => ?_⟩, first, second,
    fun {β} F universal => ⟨?_, ?_⟩⟩
  · have b : M.side y s v = M.empty := side_out M y s 0 (by omega)
    have o : M.own x v = M.empty := own_finite M x (by omega)
    cases e with
    | false => show (M.own x v, M.side y s v) = _; rw [b, o]; rfl
    | true =>
      rw [Machine.rows, turn_pair]
      show (M.side y s v, M.st (M.own x) v) = _
      have l : M.own x (v-1) = .wall ∨ M.own x (v-1) = M.empty := .inr (own_finite M x (by omega))
      have r : M.own x (v+1) = .wall ∨ M.own x (v+1) = M.empty := .inr (own_finite M x (by omega))
      have still : M.st (M.own x) v = M.empty := by
        show M.next (M.own x (v-1)) (M.own x v) (M.own x (v+1)) = _
        rw [o]; exact next_empty M l r
      rw [b, still]; rfl
  · obtain ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, _, sim, tr⟩ :=
      transfer_pattern universal (codedPair c d) (near M.both) [(0, M.sign)]
    exact ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, sim, tr⟩
  · obtain ⟨w, g, φ, hw, hg, inj, sim⟩ : Sim F.step (lines M.turn).step :=
      Sim.trans (universal _ (recode (codedPair c d) (lines M.turn))) ⟨1, 1, recode_runs _ _⟩
    refine ⟨w, g*2, φ, hw, Nat.mul_pos hg (by decide), inj, fun a => ?_, fun x loops P detects =>
      loops ?_⟩
    · rw [iter_scaled sim 2 a]
      exact congrArg (enc w φ) (two_turns M a)
    · rw [← first x, detects false]
      apply HostOccurs.of_iter (n := g)
      rw [sim, Machine.rows, lines_onLines (turn_ground M)]
      exact (detects true).1 (second x)

#print axioms halting_hidden

end CA.Showman
