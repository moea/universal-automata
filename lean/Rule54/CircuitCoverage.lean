import CircuitMasks

/-! Check a family of circuit histories one picture at a time. Every
variation from the family's reference picture must be in the dynamic mask.
This avoids comparing histories pairwise or saving their intermediate states. -/
namespace CA.Weak.CircuitOccurrence.PackedMasks

def scan (b : CA.Shape) (r : Rule) (q : Seams) (ok : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, t, s => ok t s && scan b r q ok n (t+1) (b.next r q t s)

private theorem checked_from (b : CA.Shape) (r : Rule) (q : Seams) (ok : Nat → Nat → Bool)
    (s : Nat) : ∀ n t, scan b r q ok n t (b.state r q s t) = true →
    ∀ k, t ≤ k → k < t+n → ok k (b.state r q s k) = true := by
  intro n
  induction n with
  | zero => intro t h k l u; omega
  | succ n ih =>
    intro t h k l u
    rw [scan, Bool.and_eq_true] at h
    by_cases e : k = t
    · exact e ▸ h.1
    exact ih (t+1) h.2 k (by omega) (by omega)

theorem checked {b r q ok n s} (h : scan b r q ok n 0 s = true) :
    ∀ t, t < n → ok t (b.state r q s t) = true :=
  fun t ht => checked_from b r q ok s n 0 h t (Nat.zero_le t) (by omega)

def covers (m : PackedMasks) (b : CA.Shape) (q ref s : Nat) : Bool :=
  ((s &&& b.inner) ||| m.possible q true == m.possible q true) &&
  (((s &&& b.inner) ^^^ b.inner) ||| m.possible q false == m.possible q false) &&
  (((s ^^^ ref) &&& b.inner) ||| m.dynamic q == m.dynamic q)

private theorem observed {m : PackedMasks} {b : CA.Shape} {q ref s i : Nat}
    (hi : b.inner.testBit i = true) (h : m.covers b q ref s = true) :
    (m.possible q (s.testBit i)).testBit i = true ∧
    (s.testBit i ≠ ref.testBit i → (m.dynamic q).testBit i = true) := by
  have sub (a d : Nat) (e : a ||| d = d) (hit : a.testBit i = true) : d.testBit i = true := by
    rw [← e, Nat.testBit_or, hit, Bool.true_or]
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  constructor
  · cases u : s.testBit i with
    | true => exact sub _ _ h.1.1 (by rw [Nat.testBit_and, u, hi]; rfl)
    | false => exact sub _ _ h.1.2 (by rw [Nat.testBit_xor, Nat.testBit_and, u, hi]; rfl)
  · intro diff
    apply sub _ _ h.2
    rw [Nat.testBit_and, hi, Bool.and_true, Nat.testBit_xor]
    cases h' : s.testBit i <;> cases h'' : ref.testBit i <;> simp_all

theorem frame {b : CA.Shape} {c : Chart} {m : PackedMasks} {q ref : Nat}
    {α : Type} {use : α → Prop} {draw : α → Nat} (hb : b.ok = true)
    (hw : c.W = b.W) (hh : c.H = b.H)
    (h : ∀ p, use p → covers m b q ref (draw p) = true) :
    Frame c (m.view c) q use (fun p x y => b.cell (draw p) x y) := by
  constructor
  · intro x y hx hy p hp
    simp only [view, pos, hw]
    exact (observed (CA.Shape.ok_inner hb x y (hw ▸ hx) (hh ▸ hy)) (h p hp)).1
  · intro x y hx hy p z hp hz diff
    simp only [view, pos, hw]
    have hi := CA.Shape.ok_inner hb x y (hw ▸ hx) (hh ▸ hy)
    by_cases e : b.cell (draw p) x y = b.cell ref x y
    · exact (observed hi (h z hz)).2 (fun e' => diff (e.trans (Eq.symm e')))
    · exact (observed hi (h p hp)).2 e

end CA.Weak.CircuitOccurrence.PackedMasks
