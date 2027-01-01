/-
Halting and the encoding for the wider notion of simulation, with rectangular
blocks and a fixed translation in every generation. Universal.ShowmanPatterns
treats squares that do not move. The argument is the same: the host shows
translates of the same pictures, and occurrence at an arbitrary place does not
see a translation.
-/
import Universal.ShowmanPatterns
import Universal.WideTransfer
namespace CA.Showman
open CA.Transfer CA.Wide

variable {β S Γ Q : Type}

/-- Occurrence at some place does not see a translation. -/
theorem shows_shift (L : List (Pattern β)) (v : Int × Int) (c : Config β) :
    Shows L (shift v c) ↔ Shows L c := by
  constructor
  · rintro ⟨l, hl, X, Y, h⟩
    refine ⟨l, hl, X + v.1, Y + v.2, fun p hp => ?_⟩
    have := h p hp
    show c (X + v.1 + p.1) (Y + v.2 + p.2.1) = _
    rw [Int.add_right_comm X, Int.add_right_comm Y]
    exact this
  · rintro ⟨l, hl, X, Y, h⟩
    refine ⟨l, hl, X - v.1, Y - v.2, fun p hp => ?_⟩
    have := h p hp
    show c (X - v.1 + p.1 + v.1) (Y - v.2 + p.2.1 + v.2) = _
    rw [show X - v.1 + p.1 + v.1 = X + p.1 by omega, show Y - v.2 + p.2.1 + v.2 = Y + p.2.1 by omega]
    exact this

/-- `window_decides` for the wider notion. -/
theorem window_decides_wide {F : Automaton β} {u : S → S → S → S} {o : S} {W H : Int} {g : Nat}
    {v : Int × Int} {φ : S → Int → Int → β} (r : Wide.Runs F (lines u) W H g v φ)
    (quiet : u o o o = o) (V : Int → Bool) (L : List (Pattern β)) :
    ∃ K : Nat, ∀ (a : Int → S) (j s : Nat), s < g →
      Shows L (iter F.step (g*j+s) (encRect W H φ (onLines V o a))) →
      ∃ l : Int, ∀ (a' : Int → S) (j' : Nat) (z : Int),
        (∀ d : Int, 0 ≤ d → d < K →
          iter (near u).step j a (l+d) = iter (near u).step j' a' (z+d)) →
        Shows L (iter F.step (g*j'+s) (encRect W H φ (onLines V o a'))) := by
  obtain ⟨ρ, width⟩ := width_bound L
  have hw := r.width
  let R := Route.radius F.nbhd
  have bound : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R := by
    intro p hp
    have := Route.radius_bound F.nbhd p hp
    have := Route.radius_pos F.nbhd
    omega
  let A := ρ + R*g
  have rounds (a : Int → S) (j s : Nat) :
      Shows L (iter F.step (g*j+s) (encRect W H φ (onLines V o a))) ↔
      Shows L (iter F.step s (encRect W H φ (onLines V o (iter (near u).step j a)))) := by
    rw [← shows_shift L (times j v), r.between, lines_orbit quiet]
  refine ⟨2*A + 1, fun a j s hs shown => ?_⟩
  rw [rounds] at shown
  obtain ⟨l₀, hl₀, X, Y, hit⟩ := shown
  refine ⟨(X - A) / W, fun a' j' z same =>
    (rounds _ _ _).2 ⟨l₀, hl₀, X + W * (z - (X - A) / W), Y, fun p hp => ?_⟩⟩
  have cells : ∀ x y, X - A ≤ x → x ≤ X + A →
      encRect W H φ (onLines V o (iter (near u).step j a)) x y =
      encRect W H φ (onLines V o (iter (near u).step j' a')) (x + W * (z - (X - A) / W)) y := by
    intro x y h1 h2
    have lo : (X - A) / W ≤ x / W := Int.ediv_le_ediv hw h1
    have up : x / W < (X - A) / W + (2*A + 1 : Nat) := by
      have e := Int.emod_add_mul_ediv (X - A) W
      have m := Int.emod_lt_of_pos (X - A) hw
      have k : (x - (X - A)) * 1 ≤ (x - (X - A)) * W :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have : x / W < (X - A) / W + (x - (X - A) + 1) := by
        apply Int.ediv_lt_of_lt_mul hw
        rw [Int.add_mul, Int.add_mul (x - (X - A)), Int.mul_comm ((X - A) / W)]
        omega
      omega
    have q := same (x / W - (X - A) / W) (by omega) (by omega)
    rw [show (X - A) / W + (x / W - (X - A) / W) = x / W by omega] at q
    unfold encRect onLines
    rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw), Int.add_mul_emod_self_left, q,
      show x / W + (z - (X - A) / W) = z + (x / W - (X - A) / W) by omega]
  have far := width l₀ hl₀ p hp
  have small : R*s ≤ R*g := Nat.mul_le_mul_left R (Nat.le_of_lt hs)
  have step := strip bound cells s (X + p.1) (Y + p.2.1)
    (by simp only [A] at *; omega) (by simp only [A] at *; omega)
  rw [Int.add_right_comm X, ← step]
  exact hit p hp

/-- `all_or_nothing` for the wider notion. -/
theorem all_or_nothing_wide {F : Automaton β} (M : Machine Γ Q) {word : Nat → List Γ}
    (list : Lists word) {W H : Int} {g : Nat} {v : Int × Int} {φ : Pair Γ Q → Int → Int → β}
    (r : Wide.Runs F (lines M.turn) W H g v φ) (V : Int → Bool) (L : List (Pattern β)) :
    ∃ N : Nat,
      (∃ t, ∀ n, N ≤ n → ∀ x,
        Shows L (iter F.step t (encRect W H φ (onLines V M.ground (M.opening word n x))))) ∨
      (∀ n, N ≤ n → ∀ x t,
        ¬Shows L (iter F.step t (encRect W H φ (onLines V M.ground (M.opening word n x))))) := by
  obtain ⟨K, window⟩ := window_decides_wide r (turn_ground M) V L
  by_cases ever : ∃ n, K ≤ n ∧ ∃ x t,
      Shows L (iter F.step t (encRect W H φ (onLines V M.ground (M.opening word n x))))
  · obtain ⟨n, hn, x, t, shown⟩ := ever
    have hs := Nat.mod_lt t r.delay
    rw [← Nat.div_add_mod t g] at shown
    obtain ⟨l, move⟩ := window _ _ _ hs shown
    obtain ⟨q, j, z, same⟩ := window_in_room M list hn x (t/g) l
    obtain ⟨l', move'⟩ := window _ _ _ hs (move _ j z same)
    obtain ⟨N, every⟩ := room_in_opening M list q j K l'
    refine ⟨N, .inl ⟨g*j + t%g, fun n' hn' x' => ?_⟩⟩
    obtain ⟨z', same'⟩ := every n' hn' x'
    exact move' _ j z' same'
  · exact ⟨K, .inr fun n hn x t shown => ever ⟨n, hn, x, t, shown⟩⟩

/-- `RowEncodingDetects` with W × H blocks and a translation v in every
generation. The four cells have the vertical spacing H m. -/
def RowEncodingDetectsWide (M : Machine Γ Q) (word : Nat → List Γ) (F : Automaton β) : Prop :=
  ∃ (W H : Int) (g m : Nat) (v : Int × Int) (ψ : Pair Γ Q → Int → Int → β)
    (τ : Int → Int → β) (p q : β),
    0 < W ∧ 0 < H ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ RectInjective W H ψ ∧
    (∀ s, ∃ i j, 0 ≤ i ∧ i < W ∧ 0 ≤ j ∧ j < H ∧ ψ s i j ≠ τ i j) ∧
    (∀ (r : Int → Pair Γ Q) (k : Nat) (x i j : Int), 0 ≤ i → i < W → 0 ≤ j → j < H →
      iter F.step (g*k) (planeRect W H ψ τ r) (W*x+i + k*v.1) (j + k*v.2)
        = ψ (iter (near M.both).step k r x) i j) ∧
    ∀ n x, HostOccurs F (· = stamps (H*m) p q) (planeRect W H ψ τ (M.opening word n x)) ↔ M.Halts x

/-- `SimulationHides` with W × H blocks and a translation v in every generation. -/
def SimulationHidesWide (M : Machine Γ Q) (word : Nat → List Γ) (F : Automaton β) : Prop :=
  ∃ (W H : Int) (g : Nat) (v : Int × Int) (φ : Pair Γ Q → Int → Int → β),
    Wide.Runs F (lines M.both) W H g v φ ∧
    ∀ V : Int → Bool,
      (∀ L : List (Pattern β), ∃ N : Nat,
        (∃ t, ∀ n, N ≤ n → ∀ x,
          Shows L (iter F.step t (encRect W H φ (onLines V M.ground (M.opening word n x))))) ∨
        (∀ n, N ≤ n → ∀ x,
          ¬HostOccurs F (· ∈ L) (encRect W H φ (onLines V M.ground (M.opening word n x))))) ∧
      ((∃ y, M.Halts y) → ∃ N : Nat, ∀ n, N ≤ n → ∀ x, ¬M.Halts x →
        ∀ P : Pattern β → Prop, ¬∀ r : Int → Pair Γ Q,
          r = M.opening word n x ∨ r = (near M.turn).step (M.opening word n x) →
          (SourceOccurs (near M.both).step (Present [(0, M.sign)]) r ↔
            HostOccurs F P (encRect W H φ (onLines V M.ground r))))

/-- **Halting and the encoding for the wider notion.** As
`halting_depends_on_encoding`, for every planar automaton that is
intrinsically universal with rectangular blocks and translations. -/
theorem halting_depends_on_encoding_wide (M : Machine Γ Q) (c : Coded Γ) (d : Coded Q)
    (F : Automaton β) (universal : Wide.Universal F) :
    RowEncodingDetectsWide M (listed c) F ∧ SimulationHidesWide M (listed c) F := by
  have list : Lists (listed c) := listed_lists c M.blank
  constructor
  · letI : DecidableEq (Pair Γ Q) := fun a b => Classical.propDecidable (a = b)
    obtain ⟨W, H, g, m, v, ψ, τ, p, q, hW, hH, hg, hm, ne, inj, diff, shown, tr⟩ :=
      Wide.transfer_pattern universal (codedPair c d) (near M.both) [(0, M.sign)]
    exact ⟨W, H, g, m, v, ψ, τ, p, q, hW, hH, hg, hm, ne, inj, diff, shown,
      fun n x => (tr _).symm.trans (sign_iff M list.short n x)⟩
  · obtain ⟨W, H, g, v, φ, r⟩ := universal.coded (codedPair c d) (lines M.turn)
    refine ⟨W, H, g*2, times 2 v, φ,
      ⟨r.width, r.height, Nat.mul_pos r.delay (by decide), r.inj, fun a => ?_⟩,
      fun V => ⟨fun L => ?_, ?_⟩⟩
    · rw [r.rounds 2 a]
      exact congrArg (encRect W H φ) (two_turns M a)
    · obtain ⟨N, all | no⟩ := all_or_nothing_wide M list r V L
      · exact ⟨N, .inl all⟩
      · exact ⟨N, .inr fun n hn x h => by
          obtain ⟨t, h⟩ := (hostOccurs_iff F L _).1 h
          exact no n hn x t h⟩
    · rintro ⟨y, hy⟩
      obtain ⟨N, turned⟩ := sign_turned M list hy
      refine ⟨N, fun n hn x loops P detects => loops ?_⟩
      rw [← sign_iff M list.short n x, detects _ (.inl rfl)]
      apply HostOccurs.of_iter (n := g)
      apply HostOccurs.of_shift (v := v)
      rw [r.sim, lines_onLines (turn_ground M)]
      exact (detects _ (.inr rfl)).1 (turned n hn x)

#print axioms halting_depends_on_encoding_wide

end CA.Showman
