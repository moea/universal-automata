/-
Section 8 of the paper: in the eight rules that carry the two-phase signal, a wire with one missing cell in its middle row is still, and it absorbs a signal that arrives in the right phase.
rest0 is that wire, in0 the same with a signal in its plain shape, mid0 one step later.-/
import Universal.Signals
namespace CA
def stopped (i : Int) (c : Config Bool) : Config Bool :=
  fun x y => c x y && decide (¬ (x = i ∧ y = 0))
def band : Config Bool := fun _ y => decide (-1 ≤ y ∧ y ≤ 1)
def rest0 := stopped 0 band
def in0 := stopped 0 (plain (-3))
def mid0 := stopped 0 (trailing (-2))
theorem colCases (x : Int) : x ≤ -6 ∨ x = -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega
set_option maxHeartbeats 8000000
theorem absorberGeneral (r : Rule) (h : Entries r false) :
    r.ca.step rest0 = rest0 ∧ r.ca.step in0 = mid0 ∧ r.ca.step mid0 = rest0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> funext x y <;> rw [Rule.step_eq]
  all_goals
    rcases rows y with hy | rfl | rfl | rfl | rfl | rfl | hy <;>
      rcases colCases x with hx | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx <;>
      simp only [in0, mid0, rest0, stopped, plain, band, trailing] <;>
      simp (discharger := omega) only [decide_eq_true, decide_eq_false] <;>
      simp [Rule.next, cls, *]
theorem absorber : ∀ n ∈ [3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804], let F := (Rule.ofNat n).ca.step
    F rest0 = rest0 ∧ F in0 = mid0 ∧ F mid0 = rest0 := by
  intro n hn
  apply absorberGeneral
  simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms absorber
end CA
