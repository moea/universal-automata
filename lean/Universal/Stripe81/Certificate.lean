import Universal.Stripe81.Finite
import Universal.Stripe81.Edges

/-! Extend each finite trace to a signed clock. A future tile idles in a
two-cycle. All spent tiles have entered a six-cycle by tick 528. -/
namespace CA.Stripe

def index (s : Int) : Nat :=
  if s < 0 then (s%2).toNat else
  if s < 528 then s.toNat else 528 + ((s-528)%6).toNat

def tag (k : Kind) (s : Int) := if s < 0 then idle else k

def word (u : Mode) (k : Kind) (s : Int) := state u (tag k s) (index s)

private theorem limit (s : Int) : index s ≤ 534 := by
  unfold index
  split
  · omega
  · split <;> omega

private theorem advance (u : Mode) (k : Kind) (s : Int) (h : legal k s) :
    word u k (s+1) = box.next host (edges u (tag k s)) (index s) (word u k s) := by
  change state u (tag k (s+1)) (index (s+1)) = state u (tag k s) (index s + 1)
  by_cases neg : s < 0
  · rw [show tag k s = idle by simp [tag, neg]]
    by_cases e : s = -1
    · subst s
      cases k with
      | block l m r => exact (common u l m r).trans (steady u).symm
      | _ => simp [legal] at h
    rw [show tag k (s+1) = idle by simp [tag, show s+1 < 0 by omega]]
    rcases (show index (s+1) = index s + 1 ∨ index (s+1) = 0 ∧ index s = 1 by
      simp only [index, ite_eq_left neg, ite_eq_left (show s+1 < 0 by omega)]
      omega) with a | ⟨a,b⟩
    · rw [a]
    · rw [a,b]; exact (steady u).symm
  · simp only [tag, ite_eq_right neg, ite_eq_right (show ¬ s+1 < 0 by omega)]
    rcases (show index (s+1) = index s + 1 ∨ index (s+1) = 528 ∧ index s = 533 by
      simp only [index, ite_eq_right neg, ite_eq_right (show ¬ s+1 < 0 by omega)]
      split <;> split <;> omega) with a | ⟨a,b⟩
    · rw [a]
    · rw [a,b]; exact (checked u k).2.symm

private def borders (u : Mode) (k : Kind) (s : Int) := (left k s, right k s, up u k s, down k s)

private theorem pre {s a : Int} (x w : Nat) (h : s < a) :
    trail s a x w = 0 := ite_eq_left h

private theorem post {s a : Int} (x w : Nat) (h : a < s) :
    trail s a x w = if s%2 = 0 then x else w := by
  simp [trail, show ¬ s < a by omega, show s ≠ a by omega]

private theorem early (u : Mode) (l m r : Bool) (s : Int) (h : s < 0) :
    borders u idle (index s) = borders u (.block l m r) s := by
  have he : (s-516)%2 = s%2 := by omega
  rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with p | p <;>
    simp (disch := omega) [borders, idle, index, h, p, left, right, up, down, side,
      wire, pre, port, quietH, quietV, he]

private theorem late (u : Mode) (k : Kind) (s t : Int) (hs : 528 ≤ s) (ht : 528 ≤ t)
    (hp : s%2 = t%2) : borders u k s = borders u k t := by
  have he : (s-516)%2 = (t-516)%2 := by omega
  cases k <;> simp (disch := omega) [borders, left, right, up, down, side, wire,
    post, port, quietH, quietV, hp, he]

private theorem times (u : Mode) (k : Kind) (s : Int) (h : legal k s) :
    borders u (tag k s) (index s) = borders u k s := by
  unfold tag
  split
  · cases k with
    | block l m r => exact early u l m r s (by omega)
    | _ => simp [legal] at h; omega
  · by_cases e : s < 528
    · rw [show (index s : Int) = s by simp [index, e, show ¬ s < 0 by omega]; omega]
    · apply late u <;> try omega
      all_goals simp only [index, ite_eq_right e, ite_eq_right (show ¬ s < 0 by omega)] <;> omega


def view (u : Mode) (k : Kind) (s : Int) := box.cell (word u k s)

/-- A certificate with the original 2×3 input marker on every lane. -/
def valid (u : Mode) : Valid u.f where
  view := view u
  rest := box.cell (state u idle 0)
  seed m := box.cell (state u (.cap m) 0)
  side := side
  port := port
  quietV := quietV
  quietH := quietH
  init := by
    intro l m r s x y hs hp _ _ _ _
    have h : word u (.block l m r) s = state u idle 0 := by
      by_cases e : s = 0
      · subst s; exact common u l m r
      · simp [word, index, tag, show s < 0 by omega, hp]
    unfold view
    rw [h]
  load := by intros; rfl
  dark := by
    intro x y _ _ _ _
    change box.cell (state u .blank 0) x y = false
    rw [blank u]
    simp [Shape.cell, cellAt]
  step := by
    intro k s x y h x0 x1 y0 y1
    unfold view
    rw [advance u k s h]
    exact Shape.cell_next (Shape.box_ok 64 128 (by decide) (by decide))
      host _ _ _ x y x0 x1 y0 y1
  horiz := by
    intro k s y h y0 y1 a a0 a1
    have hv := getH ((checked u (tag k s)).1 _ (limit s)) y y0 y1 a a0 a1
    have eq := times u k s h
    simp only [borders, Prod.mk.injEq] at eq
    simp only [edges, eq.1, eq.2.1] at hv
    cases k <;> exact hv
  vert := by
    intro k s x h x0 x1 a a0 a1
    have hv := getV ((checked u (tag k s)).1 _ (limit s)) x x0 x1 a a0 a1
    have eq := times u k s h
    simp only [borders, Prod.mk.injEq] at eq
    simp only [edges, eq.2.2.1, eq.2.2.2] at hv
    cases k <;> exact hv
  read := sample u

end CA.Stripe
