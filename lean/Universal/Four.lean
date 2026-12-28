import Universal.Six

/-! A four-state intrinsically universal von Neumann automaton.
Each site has a fixed program bit and one changing bit. -/
namespace CA.SmallStreet.Four
open Checker Six

def label (pass tag : Bool) : Fin 4 :=
  ⟨2 * tag.toNat + pass.toNat, by cases pass <;> cases tag <;> decide⟩

def pass (s : Fin 4) := s.val % 2 == 1
def tag (s : Fin 4) := decide (s.val >= 2)

/-- At a receiving site the two downstream neighbours display the same
tag. The horizontal one supplies the diagonal and thus the column parity.
If the test fails, the site is restoring its timing bit. -/
def rule (o w e u d : Fin 4) : Fin 4 :=
  let j := tag o
  let h := if j then e else w
  let diag := tag (if j then w else e)
  let i := j == diag
  let v := if i then d else u
  let opp := if i then u else d
  if tag opp == diag then
    let main := if diag then h else v
    let other := if diag then v else h
    let a := tag main != diag
    let b := tag other != diag && !pass other
    let bit := if pass o then b else (a && !b)
    label (pass o) (diag == bit)
  else
    label (pass o) (!tag (if j == tag h then d else u))

private theorem pass_label (p v : Bool) : pass (label p v) = p := by
  cases p <;> cases v <;> rfl

/-- The program is fixed even away from the encoded configurations. -/
theorem fixed (o w e u d : Fin 4) : pass (rule o w e u d) = pass o := by
  have same (c : Prop) [Decidable c] (p a b : Bool) :
      pass (if c then label p a else label p b) = p := by
    split <;> exact pass_label _ _
  unfold rule
  dsimp only
  exact same _ _ _ _

/-- Ages 1 and 3 show row parity. Age 2 shows checkerboard parity.
Age 0 flips the latter when the street signal is set. -/
def paint (a : Fin 4) (i j : Bool) (s : Site) : Fin 4 :=
  label (s.1 == .pass)
    (if a.val % 2 == 1 then j else ((i != j) != (a.val == 0 && s.2)))

def wrap (z : Int) : Fin 4 := ⟨(z%4).toNat, by omega⟩
def next (a : Fin 4) := wrap (a.val + 1)
def near (a : Fin 4) (outgoing : Bool) := if outgoing then wrap (a.val - 1 : Int) else next a

def ok (a : Fin 4) (i j : Bool) (o w e u d : Site) : Prop :=
  rule (paint a i j o)
    (paint (near a j) (!i) j w) (paint (near a (!j)) (!i) j e)
    (paint (near a i) i (!j) u) (paint (near a (!i)) i (!j) d) =
    paint (next a) i j (read i j (tileOut Planar.out (i == j) o.1
      (display (!i) j (if j then e else w)).h
      (display i (!j) (if i then d else u)).v))

instance (a : Fin 4) (i j : Bool) (o w e u d : Site) : Decidable (ok a i j o w e u d) := by
  unfold ok
  infer_instance

attribute [local instance] Six.decSites

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid : ∀ a i j o w e u d, ok a i j o w e u d := by decide +kernel

def layer (x y : Int) := x + y + if x%2 = 1 ∧ y%2 = 1 then 2 else 0
def age (t : Nat) (x y : Int) := wrap (t - layer x y)

private theorem symm (t : Nat) (x y : Int) : age t x y = age t y x := by
  simp only [age,layer,Int.add_comm x y,and_comm]

private theorem prev (x : Int) : odd' (x-1) = !odd' x := by
  have h := odd_succ (x-1)
  rw [Int.sub_add_cancel] at h
  simp [h]

private theorem west (t : Nat) (x y : Int) : age t (x-1) y = near (age t x y) (odd' y) := by
  apply Fin.ext
  simp only [age,layer,near,next,wrap,odd',beq_iff_eq]
  split <;> split <;> split <;> simp only <;> omega

private theorem east (t : Nat) (x y : Int) : age t (x+1) y = near (age t x y) (!odd' y) := by
  apply Fin.ext
  have en : (!odd' y) = (y%2 == 0) := by
    have e : y%2 = 0 ∨ y%2 = 1 := by omega
    rcases e with e|e <;> simp [odd',e]
  rw [en]
  simp only [age,layer,near,next,wrap,beq_iff_eq]
  split <;> split <;> split <;> simp only <;> omega

private theorem later (t : Nat) (x y : Int) : age (t+1) x y = next (age t x y) := by
  apply Fin.ext
  simp only [age,wrap,next]
  omega

def field (t : Nat) (c : Config Cell) : Config (Fin 4) :=
  fun x y => paint (age t x y) (odd' x) (odd' y) (get c x y)

theorem one (t : Nat) (c : Config Cell) :
    (VN rule).step (field t c) = field (t+1) (small.step c) := by
  funext x y
  rw [VN_step]
  simp only [field, get_step, prev, odd_succ, west, east, later]
  rw [symm t x (y-1),symm t x (y+1),west,east,symm t y x]
  exact valid _ _ _ _ _ _ _ _

theorem many (g t : Nat) (c : Config Cell) :
    iter (VN rule).step g (field t c) = field (t+g) (iter small.step g c) := by
  induction g generalizing t c with
  | zero => rfl
  | succ g ih =>
    rw [iter,one,ih,show t+1+g = t+g.succ by omega]
    rfl

variable {n : Nat}

def draw (φ : Fin n → Int → Int → Cell) (t : Nat) (z : Fin n) (x y : Int) : Fin 4 :=
  paint (age t x y) (odd' x) (odd' y) (φ z (x/2) (y/2) (odd' x) (odd' y))

private theorem coords {w : Int} (hw : 0 < w) (he : 2 ∣ w) (x : Int) :
    x / (2*w) = x/2/w ∧ x % (2*w) / 2 = x/2%w ∧
    x % (2*w) % 2 = x%2 ∧ x % (2*w) % 4 = x%4 := by
  have e := two_div w (x/2) hw (x%2) (by omega) (by omega)
  rw [show 2*(x/2) + x%2 = x by omega] at e
  have rem := Int.emod_add_mul_ediv x (2*w)
  obtain ⟨k,rfl⟩ := he
  have aux (z : Int) : (2*(2*k))*z = 4*(k*z) := by rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  rw [aux] at rem
  omega

theorem layout {w : Int} (hw : 0 < w) (he : 2 ∣ w)
    (φ : Fin n → Int → Int → Cell) (t g : Nat) (hg : 4 ∣ g) (c : Config (Fin n)) :
    field (t+g) (enc w φ c) = enc (2*w) (draw φ t) c := by
  funext x y
  obtain ⟨dx,mx,px,qx⟩ := coords hw he x
  obtain ⟨dy,my,py,qy⟩ := coords hw he y
  have eq : age t (x%(2*w)) (y%(2*w)) = age (t+g) x y := by
    apply Fin.ext
    simp only [age,layer,wrap,px,py]
    omega
  simp only [field,enc,Six.get,draw,dx,dy,mx,my,odd',px,py,eq]

theorem faithful (i j : Bool) (a b : Site) :
    paint 0 i j a = paint 0 i j b → a = b := by
  rcases a with ⟨(_|_),(_|_)⟩ <;> rcases b with ⟨(_|_),(_|_)⟩ <;>
    cases i <;> cases j <;> decide

end CA.SmallStreet.Four

namespace CA.SmallStreet.Storage
variable {n : Nat}

/-- All storage operations lie on the same diagonal. Their north exits have
odd column and even row, with coordinate sum 1 modulo 4. -/
theorem phase (z : Fin n) : Four.age 1 (2*i z+1) (2*j z) = 0 := by
  have parity : n * (n*n) % 2 = n * (n*(n*(n*n))) % 2 := by
    have aux (a b : Nat) : (a * b) % 2 = (a%2 * (b%2)) % 2 := Nat.mul_mod _ _ _
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;>
      simp only [aux n,h] <;> decide
  apply Fin.ext
  simp only [Four.age,Four.layer,Four.wrap,Fin.val_zero,
    show (2*j z) % 2 ≠ 1 by omega, and_false,ite_false]
  unfold i j half
  omega

variable (hn : 0 < n)
  (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)

section
include hn
/-- At phase 1 all the exits are simultaneously visible. -/
theorem four_exact :
    Runs (VN Four.rule).step (VN f).step (2 * width n) (delay n) := by
  have hw : 0 < width n := by unfold width half; omega
  have even : 2 ∣ width n := by unfold width half; omega
  have four : 4 ∣ delay n := by unfold delay period; omega
  refine ⟨Four.draw (code hn f) 1, by omega, by unfold delay period; omega, ?_, ?_⟩
  · intro a b h
    obtain ⟨h1,h2,h3,h4⟩ := inside a
    have e := h (2*i a+1) (2*j a) (by omega) (by omega) (by omega) (by omega)
    simp only [Four.draw,phase,show (2*i a+1)/2 = i a by omega, show (2*j a)/2 = j a by omega,
      show odd' (2*i a+1) = true by simp [odd'],
      show odd' (2*j a) = false by simp [odd']] at e
    exact decoded hn f (congrArg Prod.snd (Four.faithful _ _ _ _ e))
  · intro c
    rw [← Four.layout hw even (code hn f) 1 0 (by decide) c, Nat.add_zero,
      Four.many,code_step,Four.layout hw even _ 1 _ four]

/-- The first part exposes the 2 by 2, two-step witness of Six.simulates. -/
theorem six_exact :
    Runs (VN Six.rule).step (VN f).step (2 * width n) (delay n) := by
  have r := Six.checker.trans (checker_exact hn f)
  rw [show 2 * (delay n / 2) = delay n by unfold delay period; omega] at r
  exact r

omit hn in
theorem binary (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (VN Four.rule).step (VN g).step 2548 8232 ∧
    Runs (VN Six.rule).step (VN g).step 2548 8232 :=
  ⟨four_exact (by decide) g, six_exact (by decide) g⟩

#print axioms four_exact
#print axioms six_exact
#print axioms binary
end


end CA.SmallStreet.Storage

namespace CA.SmallStreet.Four

theorem cross {n : Nat} (hn : 0 < n) (fn : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Simulates (VN rule) (VN fn) := (Storage.four_exact hn fn).sim

theorem universal_four : IntrinsicallyUniversal (VN rule) := universal_of_vn cross

/-- Necessary tests for binary hosts. The uniform states swap, vertical
stripes swap and horizontal stripes hold. A triple of horizontal bands
passes through a transient before becoming uniform. -/
theorem probes :
    rule 0 0 0 0 0 = 2 ∧ rule 2 2 2 2 2 = 0 ∧
    rule 0 2 2 0 0 = 2 ∧ rule 2 0 0 2 2 = 0 ∧
    rule 0 0 0 2 2 = 0 ∧ rule 2 2 2 0 0 = 2 ∧
    rule 0 0 0 2 0 = 2 ∧ rule 0 0 0 0 2 = 0 ∧
    rule 2 2 2 2 0 = 0 ∧ rule 2 2 2 0 2 = 0 := by decide

#print axioms fixed
#print axioms universal_four

end CA.SmallStreet.Four
