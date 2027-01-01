/-
Halting depends on the encoding, in every intrinsically universal automaton.

Universal.Showman has the source: a one-dimensional automaton both, which is
the square of the automaton turn, a state σ and a start for every input x and
size n, such that σ occurs in the orbit of the start exactly if M halts on x.

Here F is an intrinsically universal planar automaton. It simulates turn on
every line of the plane, with some block code. The same blocks and twice the
delay simulate both. In the host orbits of the encoded starts every finite set
of patterns occurs for all inputs and all large sizes, or for no input and no
large size, so none of them detects halting. By Universal.Transfer there is
another encoding of the same rows in F under which one pattern on four cells
detects it.
-/
import Universal.Showman
namespace CA.Showman
open CA.Transfer

variable {β S Γ Q : Type}

/-! ### A bounded region of the host and a bounded window of the row -/

/-- The row r on every line whose height is in V, and the letter o on all other
lines. With V = {0} this is a single row, with V everything it has constant
columns. -/
def onLines (V : Int → Bool) (o : S) (r : Int → S) : Config S := fun x y => if V y then r x else o

/-- Some pattern of the list L occurs in the configuration c, at some translate. -/
def Shows (L : List (Pattern β)) (c : Config β) : Prop := ∃ l ∈ L, ∃ X Y : Int, occursAt l c X Y

theorem hostOccurs_iff (F : Automaton β) (L : List (Pattern β)) (c : Config β) :
    HostOccurs F (· ∈ L) c ↔ ∃ t, Shows L (iter F.step t c) :=
  ⟨fun ⟨l, hl, t, h⟩ => ⟨t, l, hl, h⟩, fun ⟨t, l, hl, h⟩ => ⟨l, hl, t, h⟩⟩

theorem lines_onLines {u : S → S → S → S} {o : S} (quiet : u o o o = o) (V : Int → Bool)
    (r : Int → S) : (lines u).step (onLines V o r) = onLines V o ((near u).step r) := by
  funext x y
  rw [lines_step]
  unfold onLines
  cases V y
  · exact quiet
  · exact (near_step u r x).symm

theorem lines_orbit {u : S → S → S → S} {o : S} (quiet : u o o o = o) (V : Int → Bool) (j : Nat)
    (r : Int → S) :
    iter (lines u).step j (onLines V o r) = onLines V o (iter (near u).step j r) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    show iter (lines u).step j ((lines u).step (onLines V o r)) = _
    rw [lines_onLines quiet, ih]
    rfl

/-- If two configurations agree on a vertical strip, up to a horizontal
translation, then they agree after s steps on the strip without R s columns on
either side. -/
theorem strip {F : Automaton β} {R : Nat} (bound : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R)
    {c d : Config β} {lo hi v : Int}
    (same : ∀ x y, lo ≤ x → x ≤ hi → c x y = d (x+v) y) (s : Nat) :
    ∀ x y, lo + ↑(R*s) ≤ x → x + ↑(R*s) ≤ hi →
      iter F.step s c x y = iter F.step s d (x+v) y := by
  induction s with
  | zero => intro x y h1 h2; exact same x y (by omega) (by omega)
  | succ s ih =>
    intro x y h1 h2
    rw [Nat.mul_succ] at h1 h2
    rw [iter_add _ s 1, iter_add _ s 1]
    show F.rule _ = F.rule _
    congr 1
    funext k
    have b := bound _ (List.get_mem F.nbhd k)
    rw [ih _ _ (by omega) (by omega), Int.add_right_comm x]

/-- The cells of finitely many patterns lie in a bounded strip. -/
theorem width_bound (L : List (Pattern β)) : ∃ ρ : Nat, ∀ l ∈ L, ∀ p ∈ l, p.1.natAbs ≤ ρ := by
  have one (l : Pattern β) : ∃ ρ : Nat, ∀ p ∈ l, p.1.natAbs ≤ ρ := by
    induction l with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons p l ih =>
      obtain ⟨ρ, h⟩ := ih
      refine ⟨ρ + p.1.natAbs, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · have := h r hr; omega
  induction L with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons l L ih =>
    obtain ⟨ρ, h⟩ := ih
    obtain ⟨ρ', h'⟩ := one l
    refine ⟨ρ + ρ', fun k hk p hp => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · have := h' p hp; omega
    · have := h k hk p hp; omega

/-- **Patterns of the host and windows of the source.** Let F simulate the
rule u on all lines, with side w, delay g and block code φ. For a finite set L
of patterns of F there is a width K, which depends on F, the simulation and L
only, such that an occurrence of L at the host step g j + s with s < g, from
any row r, comes from a window of K sites in generation j: whenever some row
r' shows the same window in some generation j', the set L occurs at the host
step g j' + s from r'. -/
theorem window_decides {F : Automaton β} {u : S → S → S → S} {o : S} {w : Int} {g : Nat}
    {φ : S → Int → Int → β} (hw : 0 < w)
    (sim : ∀ c, iter F.step g (enc w φ c) = enc w φ ((lines u).step c))
    (quiet : u o o o = o) (V : Int → Bool) (L : List (Pattern β)) :
    ∃ K : Nat, ∀ (r : Int → S) (j s : Nat), s < g →
      Shows L (iter F.step (g*j+s) (enc w φ (onLines V o r))) →
      ∃ l : Int, ∀ (r' : Int → S) (j' : Nat) (z : Int),
        (∀ d : Int, 0 ≤ d → d < K →
          iter (near u).step j r (l+d) = iter (near u).step j' r' (z+d)) →
        Shows L (iter F.step (g*j'+s) (enc w φ (onLines V o r'))) := by
  obtain ⟨ρ, width⟩ := width_bound L
  let R := Route.radius F.nbhd
  have bound : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R := by
    intro p hp
    have := Route.radius_bound F.nbhd p hp
    have := Route.radius_pos F.nbhd
    omega
  let A := ρ + R*g
  have rounds (r : Int → S) (j s : Nat) : iter F.step (g*j+s) (enc w φ (onLines V o r)) =
      iter F.step s (enc w φ (onLines V o (iter (near u).step j r))) := by
    rw [iter_add, iter_scaled sim, lines_orbit quiet]
  refine ⟨2*A + 1, fun r j s hs => ?_⟩
  rintro ⟨l₀, hl₀, X, Y, hit⟩
  refine ⟨(X - A) / w, fun r' j' z same => ⟨l₀, hl₀, X + w * (z - (X - A) / w), Y, fun p hp => ?_⟩⟩
  rw [rounds] at hit ⊢
  have cells : ∀ x y, X - A ≤ x → x ≤ X + A →
      enc w φ (onLines V o (iter (near u).step j r)) x y =
      enc w φ (onLines V o (iter (near u).step j' r')) (x + w * (z - (X - A) / w)) y := by
    intro x y h1 h2
    have lo : (X - A) / w ≤ x / w := Int.ediv_le_ediv hw h1
    have up : x / w < (X - A) / w + (2*A + 1 : Nat) := by
      have e := Int.emod_add_mul_ediv (X - A) w
      have m := Int.emod_lt_of_pos (X - A) hw
      have k : (x - (X - A)) * 1 ≤ (x - (X - A)) * w :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have : x / w < (X - A) / w + (x - (X - A) + 1) := by
        apply Int.ediv_lt_of_lt_mul hw
        rw [Int.add_mul, Int.add_mul (x - (X - A)), Int.mul_comm ((X - A) / w)]
        omega
      omega
    have q := same (x / w - (X - A) / w) (by omega) (by omega)
    rw [show (X - A) / w + (x / w - (X - A) / w) = x / w by omega] at q
    unfold enc onLines
    rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw), Int.add_mul_emod_self_left, q,
      show x / w + (z - (X - A) / w) = z + (x / w - (X - A) / w) by omega]
  have far := width l₀ hl₀ p hp
  have small : R*s ≤ R*g := Nat.mul_le_mul_left R (Nat.le_of_lt hs)
  have step := strip bound cells s (X + p.1) (Y + p.2.1)
    (by simp only [A] at *; omega) (by simp only [A] at *; omega)
  rw [Int.add_right_comm X, ← step]
  exact hit p hp

/-- **Patterns of the host as words of the source.** Let F simulate the rule u on
all lines. For every finite set L of patterns of F there are a length K and a
set W of words of this length such that, for every row r, a pattern of L occurs
in the orbit of the encoding of r under F exactly if a word of W occurs in the
orbit of r under u. -/
theorem patterns_as_words {F : Automaton β} {u : S → S → S → S} {o : S} {w : Int} {g : Nat}
    {φ : S → Int → Int → β} (hw : 0 < w) (hg : 0 < g)
    (sim : ∀ c, iter F.step g (enc w φ c) = enc w φ ((lines u).step c))
    (quiet : u o o o = o) (V : Int → Bool) (L : List (Pattern β)) :
    ∃ (K : Nat) (W : (Fin K → S) → Prop), ∀ r : Int → S,
      HostOccurs F (· ∈ L) (enc w φ (onLines V o r)) ↔
        ∃ (j : Nat) (z : Int), W fun d => iter (near u).step j r (z + d.val) := by
  obtain ⟨K, window⟩ := window_decides hw sim quiet V L
  refine ⟨K, fun v => ∃ s, s < g ∧ ∀ (r : Int → S) (j : Nat) (z : Int),
    (∀ d : Fin K, v d = iter (near u).step j r (z + d.val)) →
      Shows L (iter F.step (g*j+s) (enc w φ (onLines V o r))), fun r => ?_⟩
  rw [hostOccurs_iff]
  constructor
  · rintro ⟨t, shown⟩
    have hs := Nat.mod_lt t hg
    rw [← Nat.div_add_mod t g] at shown
    obtain ⟨l, move⟩ := window _ _ _ hs shown
    refine ⟨t/g, l, t%g, hs, fun r' j' z same => move r' j' z fun d h0 h1 => ?_⟩
    have := same ⟨d.toNat, by omega⟩
    simpa [Int.toNat_of_nonneg h0] using this
  · rintro ⟨j, z, s, _, all⟩
    exact ⟨g*j+s, all r j z fun _ => rfl⟩

/-! ### The theorem -/

/-- The blank letter of the source. -/
def Machine.ground (M : Machine Γ Q) : Pair Γ Q := (M.empty, M.empty)

theorem turn_ground (M : Machine Γ Q) : M.turn M.ground M.ground M.ground = M.ground := rfl

/-- **All or nothing.** Let F simulate turn on all lines. For every finite set
L of patterns of F there are N and a host step t such that L occurs at step t
from the starts of all inputs in all sizes n ≥ N, or there is N such that L
occurs at no step from the start of any input in any size n ≥ N. -/
theorem all_or_nothing {F : Automaton β} (M : Machine Γ Q) {word : Nat → List Γ} (list : Lists word)
    {w : Int} {g : Nat} {φ : Pair Γ Q → Int → Int → β} (hw : 0 < w) (hg : 0 < g)
    (sim : ∀ c, iter F.step g (enc w φ c) = enc w φ ((lines M.turn).step c))
    (V : Int → Bool) (L : List (Pattern β)) :
    ∃ N : Nat,
      (∃ t, ∀ n, N ≤ n → ∀ x,
        Shows L (iter F.step t (enc w φ (onLines V M.ground (M.opening word n x))))) ∨
      (∀ n, N ≤ n → ∀ x t,
        ¬Shows L (iter F.step t (enc w φ (onLines V M.ground (M.opening word n x))))) := by
  obtain ⟨K, window⟩ := window_decides hw sim (turn_ground M) V L
  by_cases ever : ∃ n, K ≤ n ∧ ∃ x t,
      Shows L (iter F.step t (enc w φ (onLines V M.ground (M.opening word n x))))
  · obtain ⟨n, hn, x, t, shown⟩ := ever
    have hs := Nat.mod_lt t hg
    rw [← Nat.div_add_mod t g] at shown
    -- the occurrence is also shown from a single room, and hence from every start
    obtain ⟨l, move⟩ := window _ _ _ hs shown
    obtain ⟨q, j, z, same⟩ := window_in_room M list hn x (t/g) l
    obtain ⟨l', move'⟩ := window _ _ _ hs (move _ j z same)
    obtain ⟨N, every⟩ := room_in_opening M list q j K l'
    refine ⟨N, .inl ⟨g*j + t%g, fun n' hn' x' => ?_⟩⟩
    obtain ⟨z', same'⟩ := every n' hn' x'
    exact move' _ j z' same'
  · exact ⟨K, .inr fun n hn x t shown => ever ⟨n, hn, x, t, shown⟩⟩

/-- A numbering of the states of a track and of the source. -/
def codedCell (c : Coded Γ) (d : Coded Q) : Coded (Cell Γ Q) :=
  let a := (codedBool).sum (c.prod ((Coded.fin 1).sum d))
  { m := a.m
    enc := fun s => a.enc (match s with
      | .wall => .inl true
      | .halted => .inl false
      | .tape b none => .inr (b, .inl 0)
      | .tape b (some q) => .inr (b, .inr q))
    dec := fun i => match a.dec i with
      | .inl true => .wall
      | .inl false => .halted
      | .inr (b, .inl _) => .tape b none
      | .inr (b, .inr q) => .tape b (some q)
    dec_enc := fun s => by
      rw [a.dec_enc]
      cases s with
      | wall => rfl
      | halted => rfl
      | tape b q => cases q <;> rfl }

def codedPair (c : Coded Γ) (d : Coded Q) : Coded (Pair Γ Q) := (codedCell c d).prod (codedCell c d)

/-- The start r_x for an input x: the size is the length of x. -/
def Machine.row (M : Machine Γ Q) (word : Nat → List Γ) (x : List Γ) : Int → Pair Γ Q :=
  M.opening word x.length x

/-- **An encoding of rows under which four cells detect halting.** There are a
block ψ s for every state s of near M.both and one further block τ, all
different, with side w, a delay g, a multiplier m and states p ≠ q of F, such
that, with E r = plane w ψ τ r, the plane that has the blocks of the row r in
one row of blocks and the block τ everywhere else:

* at step g k the row of blocks shows generation k of r under near M.both;
* for every row r, the state M.sign occurs in the orbit of r under near M.both
  exactly if the pattern p, p, q, q on four cells of a column, at the spacing
  w m, occurs in the orbit of E r under F;
* for all n and x, this pattern occurs in the orbit of E (M.opening word n x)
  exactly if M halts on x.

E is the encoding of Theorem 6.4 of the census (`transfer_pattern`) for this
automaton and this state. It encodes rows only. It is not the encoding of a
block simulation of the planar automaton lines M.both: F simulates an automaton
that runs near M.both on one line and sends a signal away from it. -/
def RowEncodingDetects (M : Machine Γ Q) (word : Nat → List Γ) (F : Automaton β) : Prop :=
  ∃ (w : Int) (g m : Nat) (ψ : Pair Γ Q → Int → Int → β) (τ : Int → Int → β) (p q : β),
    0 < w ∧ 0 < g ∧ 0 < m ∧ p ≠ q ∧ BlockInjective w ψ ∧
    (∀ s, ∃ i j, 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w ∧ ψ s i j ≠ τ i j) ∧
    (∀ (r : Int → Pair Γ Q) (k : Nat) (x i j : Int), 0 ≤ i → i < w → 0 ≤ j → j < w →
      iter F.step (g*k) (plane w ψ τ r) (w*x+i) j = ψ (iter (near M.both).step k r x) i j) ∧
    TransfersUnder F (plane w ψ τ) (near M.both).step (Present [(0, M.sign)])
      (· = stamps (w*m) p q) ∧
    ∀ n x, HostOccurs F (· = stamps (w*m) p q) (plane w ψ τ (M.opening word n x)) ↔ M.Halts x

/-- **A block simulation under which no finite set of patterns detects
halting.** F block-simulates the planar automaton lines M.both, which applies
near M.both on every line of the plane: there are a block code φ, side w and
delay g with F^g (enc w φ a) = enc w φ (lines M.both a) for every configuration
a of the plane. This is `Runs F.step (lines M.both).step w g` with the code φ
named; like there, no translation is allowed. For this one simulation, for every set V of lines, and with
E r = enc w φ (onLines V M.ground r), the encoding of the configuration that
has the row r on the lines of V and blanks elsewhere:

1. For every finite set L of patterns of F there is N such that either some
   pattern of L occurs in the orbit of E (M.opening word n x) for all n ≥ N and
   all x, and moreover at a host step t that is the same for all of them, or no
   pattern of L occurs in the orbit for any n ≥ N and any x.
2. If M halts on inputs of unbounded length and fails to halt on inputs of
   unbounded length, then for no finite set L of patterns of F and no m does
   "some pattern of L occurs in the orbit of E (M.row word x)" hold, among the
   inputs x with at least m letters, exactly for those on which M halts.
3. If M halts on some input, there is N such that for all n ≥ N and every x on
   which M does not halt, no set P of patterns of F, finite or infinite, serves
   the two rows M.opening word n x and its successor under near M.turn: it is
   not true of both rows r that M.sign occurs in the orbit of r under near
   M.both exactly if some pattern of P occurs in the orbit of E r under F.

With V = {0} the configurations E (M.opening word n x) differ in finitely many
cells from the doubly periodic configuration with the block of the blank
everywhere (`single_finite`). -/
def SimulationHides (M : Machine Γ Q) (word : Nat → List Γ) (F : Automaton β) : Prop :=
  ∃ (w : Int) (g : Nat) (φ : Pair Γ Q → Int → Int → β),
    0 < w ∧ 0 < g ∧ BlockInjective w φ ∧
    (∀ a, iter F.step g (enc w φ a) = enc w φ ((lines M.both).step a)) ∧
    ∀ V : Int → Bool,
      (∀ L : List (Pattern β), ∃ N : Nat,
        (∃ t, ∀ n, N ≤ n → ∀ x,
          Shows L (iter F.step t (enc w φ (onLines V M.ground (M.opening word n x))))) ∨
        (∀ n, N ≤ n → ∀ x,
          ¬HostOccurs F (· ∈ L) (enc w φ (onLines V M.ground (M.opening word n x))))) ∧
      ((∀ m : Nat, ∃ x : List Γ, m ≤ x.length ∧ M.Halts x) →
        (∀ m : Nat, ∃ x : List Γ, m ≤ x.length ∧ ¬M.Halts x) →
        ∀ L : List (Pattern β), ¬∃ m : Nat, ∀ x : List Γ, m ≤ x.length →
          (HostOccurs F (· ∈ L) (enc w φ (onLines V M.ground (M.row word x))) ↔ M.Halts x)) ∧
      ((∃ y, M.Halts y) → ∃ N : Nat, ∀ n, N ≤ n → ∀ x, ¬M.Halts x →
        ∀ P : Pattern β → Prop, ¬∀ r : Int → Pair Γ Q,
          r = M.opening word n x ∨ r = (near M.turn).step (M.opening word n x) →
          (SourceOccurs (near M.both).step (Present [(0, M.sign)]) r ↔
            HostOccurs F P (enc w φ (onLines V M.ground r))))

/-- **Whether a fixed pattern detects halting depends on the encoding.**

Let M be a Turing machine with finitely many symbols and states. The
one-dimensional automaton near M.both, its state M.sign and the rows
M.opening (listed c) n x, for every size n and every input x, depend on M only.
Each row is blank outside a finite interval (`opening_finite`), and the state
occurs in the orbit of the row exactly if M halts on x.

For every intrinsically universal planar automaton F, and for this same
automaton, state and family of rows:

* F has an encoding of rows under which one pattern on four cells occurs in the
  orbit of the encoded row exactly if M halts on x (`RowEncodingDetects`);
* F block-simulates the planar automaton lines M.both with an encoding under
  which every finite set of patterns occurs for all inputs in all large sizes or
  for no input in any large size, so that none detects halting
  (`SimulationHides`).

Order of the quantifiers: M; the automaton, the state and the rows; F; the two
encodings; for the second, the set of lines, the set of patterns, N and t; and
last n and x. -/
theorem halting_depends_on_encoding (M : Machine Γ Q) (c : Coded Γ) (d : Coded Q) :
    (∀ n x, SourceOccurs (near M.both).step (Present [(0, M.sign)]) (M.opening (listed c) n x) ↔
      M.Halts x) ∧
    ∀ {β : Type} (F : Automaton β), IntrinsicallyUniversal F →
      RowEncodingDetects M (listed c) F ∧ SimulationHides M (listed c) F := by
  have list : Lists (listed c) := listed_lists c M.blank
  refine ⟨sign_iff M list.short, fun {β} F universal => ⟨?_, ?_⟩⟩
  · obtain ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, diff, shown, tr⟩ :=
      transfer_pattern universal (codedPair c d) (near M.both) [(0, M.sign)]
    exact ⟨w, g, m, ψ, τ, p, q, hw, hg, hm, ne, inj, diff, shown, tr,
      fun n x => (tr _).symm.trans (sign_iff M list.short n x)⟩
  · obtain ⟨w, g, φ, hw, hg, inj, sim⟩ : Sim F.step (lines M.turn).step :=
      Sim.trans (universal _ (recode (codedPair c d) (lines M.turn))) ⟨1, 1, recode_runs _ _⟩
    have fate := fun V L => all_or_nothing M list hw hg sim V L
    refine ⟨w, g*2, φ, hw, Nat.mul_pos hg (by decide), inj, fun a => ?_, fun V => ⟨?_, ?_, ?_⟩⟩
    · rw [iter_scaled sim 2 a]
      exact congrArg (enc w φ) (two_turns M a)
    · intro L
      obtain ⟨N, all | no⟩ := fate V L
      · exact ⟨N, .inl all⟩
      · exact ⟨N, .inr fun n hn x h => by
          obtain ⟨t, h⟩ := (hostOccurs_iff F L _).1 h
          exact no n hn x t h⟩
    · rintro yes no L ⟨m, detects⟩
      obtain ⟨N, all | never⟩ := fate V L
      · obtain ⟨x, hx, loops⟩ := no (N + m)
        obtain ⟨t, all⟩ := all
        exact loops ((detects x (by omega)).1
          ((hostOccurs_iff F L _).2 ⟨t, all x.length (by omega) x⟩))
      · obtain ⟨x, hx, halts⟩ := yes (N + m)
        obtain ⟨t, h⟩ := (hostOccurs_iff F L _).1 ((detects x (by omega)).2 halts)
        exact never x.length (by omega) x t h
    · rintro ⟨y, hy⟩
      obtain ⟨N, turned⟩ := sign_turned M list hy
      refine ⟨N, fun n hn x loops P detects => loops ?_⟩
      rw [← sign_iff M list.short n x, detects _ (.inl rfl)]
      apply HostOccurs.of_iter (n := g)
      rw [sim, lines_onLines (turn_ground M)]
      exact (detects _ (.inr rfl)).1 (turned n hn x)

/-! ### Remarks on the statement -/

/-- A single row under a block code: one block per letter in one row of blocks,
and the block of the blank everywhere else. -/
theorem enc_single (w : Int) (φ : S → Int → Int → β) (o : S) (r : Int → S) :
    enc w φ (onLines (· == 0) o r) = plane w φ (φ o) r := by
  funext x y
  unfold enc onLines plane
  by_cases h : y / w = 0 <;> simp [h]

/-- For single rows the starts of the second encoding are finite perturbations
of the doubly periodic configuration of blank blocks. -/
theorem single_finite (M : Machine Γ Q) {word : Nat → List Γ} {w : Int} (hw : 0 < w)
    (φ : Pair Γ Q → Int → Int → β) (n : Nat) (x : List Γ) (X Y : Int)
    (out : X < w * -(n * pitch n) ∨ w * ((x.length:Int) + 2) ≤ X ∨ Y < 0 ∨ w ≤ Y) :
    enc w φ (onLines (· == 0) M.ground (M.opening word n x)) X Y
      = enc w φ (fun _ _ => M.ground) X Y := by
  have blank : enc w φ (fun _ _ => M.ground) = plane w φ (φ M.ground) fun _ => M.ground := by
    funext x y
    unfold enc plane
    split <;> rfl
  rw [enc_single, blank]
  exact plane_finite hw φ _ _ _ _ _ (fun i h => opening_finite M n x (by omega)) X Y out

/-- Under the second encoding no set of patterns of F, finite or infinite,
transfers the occurrence of M.sign from all rows, if M halts on some input and
not on some other. -/
theorem SimulationHides.no_transfer {M : Machine Γ Q} {word : Nat → List Γ} {F : Automaton β}
    (h : SimulationHides M word F) (yes : ∃ y, M.Halts y) (no : ∃ x, ¬M.Halts x) :
    ∃ (w : Int) (g : Nat) (φ : Pair Γ Q → Int → Int → β),
      0 < w ∧ 0 < g ∧ BlockInjective w φ ∧
      (∀ a, iter F.step g (enc w φ a) = enc w φ ((lines M.both).step a)) ∧
      ∀ (V : Int → Bool) (P : Pattern β → Prop),
        ¬TransfersUnder F (fun r => enc w φ (onLines V M.ground r)) (near M.both).step
          (Present [(0, M.sign)]) P := by
  obtain ⟨w, g, φ, hw, hg, inj, sim, rest⟩ := h
  refine ⟨w, g, φ, hw, hg, inj, sim, fun V P tr => ?_⟩
  obtain ⟨x, hx⟩ := no
  obtain ⟨N, h⟩ := (rest V).2.2 yes
  exact h N (Nat.le_refl N) x hx P fun r _ => tr r

/-- A machine for which the hypotheses hold and halting is decidable: it moves
to the right until it finds the letter true. -/
def seeker : Machine Bool (Fin 1) := ⟨false, 0, fun q a => if a then none else some (false, true, q)⟩

theorem seeker_halts (x : List Bool) : seeker.Halts (true :: x) := .stop rfl

theorem seeker_loops (m : Nat) : ¬seeker.Halts (List.replicate m false) := by
  have never : ∀ {q p u}, seeker.HaltsFrom q p u → (∀ i, u i = false) → False := by
    intro q p u h
    induction h with
    | stop e => intro z; rw [z] at e; cases e
    | right e _ ih =>
      intro z
      rw [z] at e
      cases e
      apply ih
      intro i
      unfold write
      split
      · rfl
      · exact z i
    | left e _ _ => intro z; rw [z] at e; cases e
  intro h
  apply never h
  intro i
  show ((List.replicate m false)[i]?).getD false = false
  rw [List.getElem?_replicate]
  split <;> rfl

/-- Both hypotheses of the second clause of SimulationHides hold for it. -/
theorem seeker_mixed :
    (∀ m : Nat, ∃ x : List Bool, m ≤ x.length ∧ seeker.Halts x) ∧
    (∀ m : Nat, ∃ x : List Bool, m ≤ x.length ∧ ¬seeker.Halts x) :=
  ⟨fun m => ⟨true :: List.replicate m false, by simp, seeker_halts _⟩,
   fun m => ⟨List.replicate m false, by simp, seeker_loops m⟩⟩

#print axioms two_turns
#print axioms listed_lists
#print axioms sign_iff
#print axioms opening_finite
#print axioms all_or_nothing
#print axioms halting_depends_on_encoding
#print axioms single_finite
#print axioms SimulationHides.no_transfer
#print axioms seeker_mixed

end CA.Showman
