/- Facts used by the written construction of a schedule from a local rule in the clock supplement. -/
import Universal.Clock.Bound
namespace CA.Clock
variable {q : Nat}
-- One-hot words cover the configuration at each cell, including the empty word.
def matchAt (B : Automaton (Fin q)) (c : Config (Fin q)) (p : Pt)
    (w : Fin B.nbhd.length → Fin q) :=
  ∀ i, c (p.1 + (B.nbhd.get i).1) (p.2 + (B.nbhd.get i).2) = w i

theorem matching (B : Automaton (Fin q)) (c : Config (Fin q)) (p : Pt) (s : Fin q) :
    (∃ w, B.rule w = s ∧ matchAt B c p w) ↔ B.step c p.1 p.2 = s := by
  constructor
  · rintro ⟨w,r,k⟩
    exact (congrArg B.rule (funext k)).trans r
  · exact fun e => ⟨_,e,fun _ => rfl⟩

def hop (x : Int) := if x < 0 then -1 else if x = 0 then 0 else (1 : Int)
theorem movement (x : Int) (k : Nat) (h : - (k : Int) ≤ x ∧ x ≤ k) :
    ∃ steps : List Int, steps.length = k ∧ (∀ i ∈ steps, i = -1 ∨ i = 0 ∨ i = 1) ∧
    steps.sum = -x := by
  induction k generalizing x with
  | zero => exact ⟨[],rfl,by simp,by simp; omega⟩
  | succ k ih =>
    have s : hop x = -1 ∨ hop x = 0 ∨ hop x = 1 := by unfold hop; (repeat' first | split) <;> omega
    obtain ⟨a,l,b,v⟩ := ih (x-hop x) (by unfold hop; (repeat' first | split) <;> omega)
    exact ⟨-hop x :: a,by simp [l],by simp only [List.forall_mem_cons]; exact ⟨by omega,b⟩,
      by rw [List.sum_cons,v]; omega⟩

def half (k : Nat) := (k+1)/2
def width (k : Nat) : Nat → Nat
  | 0 => k
  | d+1 => width (half k) d
def tree (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => half k + tree (half k) d
def wires (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => k + wires (half k) d

theorem tree_cost (k d : Nat) : wires k d + width k d = tree k d + k := by
  induction d generalizing k with
  | zero => simp [tree,width,wires]
  | succ d ih => rw [wires,width,tree]; have := ih (half k); omega

theorem root (k d : Nat) (hi : k ≤ 2^d) :
    width k d = if k = 0 then 0 else 1 := by
  induction d generalizing k with
  | zero => rw [width]; simp at hi; split <;> omega
  | succ d ih =>
    rw [Nat.pow_succ] at hi
    rw [width,ih _ (by unfold half; omega)]
    unfold half; split <;> split <;> omega

theorem tree_bound (k d : Nat) : tree k d ≤ k-1+d := by
  induction d generalizing k with
  | zero => simp [tree]
  | succ d ih => rw [tree]; have := ih (half k); unfold half at *; omega

theorem short_tree (k d : Nat) (hk : 0 < k)
    (minimal : ∀ j, k ≤ 2^j → d ≤ j) : tree k d ≤ 2*(k-1) := by
  have aux (j : Nat) : j+1 ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have := aux (k-1)
  have := minimal (k-1) (by omega)
  have := tree_bound k d
  omega

-- Formula for total vertex and edge counts. Z counts the final OR gates.
theorem budget (q m r K F A Z d : Nat)
    (fan : F ≤ 2*(m*r-q)) (tests : A ≤ 2*(m*r-r)) (joins : Z ≤ r+q*d)
    (qm : q ≤ m*r) (rm : r ≤ m*r) :
    let V := q + F + q*m*K + A + Z
    let E := V + m*r - q
    V ≤ E ∧ E ≤ q*m*K + 5*(m*r) + q*d := by dsimp; omega

theorem empty_case (B : Automaton (Fin 0)) :
    Runs (Street Planar.out).step B.step 1 1 := by
  refine ⟨fun s => Fin.elim0 s,by decide,by decide,?_,?_⟩
  · intro s; exact Fin.elim0 s
  · intro c; exact Fin.elim0 (c 0 0)

#print axioms matching
#print axioms movement
#print axioms short_tree
#print axioms budget
end CA.Clock

namespace CA.Clock
-- Every five-input binary truth table has some k in [0,32] words mapping to 1.
def binaryCables (k : Nat) :=
  2 + (2+32)*tree 5 3 + 2*5*(1+tree 16 4) + tree k 5 + tree (32-k) 5 + 5*32 - 2

theorem binary_five : (∀ k < 33, binaryCables k ≤ 560) ∧
    binaryCables 1 = 560 ∧ binaryCables 14 = 559 ∧ binaryCables 16 = 556 ∧
    41600 * 560 = 23296000 ∧ 537600 * 560 * 17 = 5117952000 := by decide +kernel
#print axioms binary_five
end CA.Clock
