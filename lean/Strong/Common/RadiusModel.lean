import FinitePattern
import U15

/-! Space measured on a drawn picture. A list may use any enumeration
    or repeat the same site. The observation predicate sees only the plane. -/
namespace CA.RadiusLower
open Rule54Lean Tag SourceMachine U15Universal Gate

/-- The source input size counts the two explicit side lists. -/
def size (t : Tape) : Nat := t.left.length + t.right.length

/-- Program p and data d are self-delimiting unary words, followed by
    the unary payload length and the n bits of i, low bit first.
    A final marker ensures even a zero suffix occurs on the actual tape. -/
def code (p d n i : Nat) : Tape :=
  ⟨[],false,List.replicate p true ++ [false] ++ List.replicate d true ++ [false] ++
    List.replicate n true ++ [false] ++ (List.range n).map i.testBit ++ [true]⟩

theorem code_size (p d n i : Nat) : size (code p d n i) = p+d+2*n+4 := by
  simp [code,size]
  omega

def Fits (s : Sites) (r : Nat) : Prop := ∀ x y, r < dist x y → draw s x y = false

/-- Only sites with the indicated values of x+y can vary with the input.
    This permits arbitrary fixed hardware elsewhere. -/
def OnLines (E : Tape → Sites) (lines : List Int) : Prop :=
  ∀ t u x y, x+y ∉ lines → draw (E t) x y = draw (E u) x y

variable {N : Nat} (U : Machine (Fin N)) (q : Fin N)

def Halts (t : Tape) : Prop := ∃ k, StopsIn (sourceStep U) k (q,t)

def Correct (E : Tape → Sites) (test : Scene → Prop) : Prop :=
  ∀ t, Halts U q t ↔ test (draw (E t))

end CA.RadiusLower
