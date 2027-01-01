import Universal.Typical.Count
import Universal.Typical.Orbit

/-! Orbit records and the exceptional events in the five-site quotient. -/
namespace CA.Typical
open BlockLower

abbrev Trace (q m : Nat) := Fin m → Word q

variable {q m : Nat}

/-- The m words after the fixed initial word. -/
def record (hq : 1024 ≤ q) (m : Nat) (f : Table q q) : Trace q m :=
  fun j => traj hq f (j.val+1)

/-- Insert the initial word at the front, including at m = 0. -/
def frame (hq : 1024 ≤ q) (z : Trace q m) (i : Fin (m+1)) : Word q :=
  Fin.cases (initial hq) z i

def Bad (hq : 1024 ≤ q) (z : Trace q m) : Prop :=
  (∃ j a, z j = fun _ => a) ∨
  (∃ (i : Fin (m+1)) (j : Fin m) (r : Fin 5), i.val < j.val+1 ∧
    z j = rotate (frame hq z i) r) ∨
  (∃ a, ∀ j k, z j k ≠ a)

def words (q : Nat) := (Coded.fin q).vector 5

theorem words_full (q : Nat) : BlockLower.Full (words q) :=
  full_vector (fun _ => rfl : BlockLower.Full (Coded.fin q)) _

theorem words_size (q : Nat) : (words q).m = q^5 := Coded.vector_size _ _

theorem traces_size (q m : Nat) : ((words q).vector m).m = q^(5*m) := by
  rw [Coded.vector_size, words_size, Nat.pow_mul]

end CA.Typical
