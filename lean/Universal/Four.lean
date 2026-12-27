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

theorem recover {s r : Cell} (x y : Int)
    (h : ∀ (t : Nat) (i j : Int), i/2 = x → j/2 = y →
      paint (age t i j) (odd' i) (odd' j) (s (odd' i) (odd' j)) =
      paint (age t i j) (odd' i) (odd' j) (r (odd' i) (odd' j))) : s = r := by
  funext a b
  let i := 2*x + (if a then 1 else 0)
  let j := 2*y + (if b then 1 else 0)
  let t := (layer i j % 4).toNat
  have active : age t i j = 0 := by
    apply Fin.ext
    simp only [age,wrap,t,Fin.val_zero]
    omega
  have e := h t i j (by unfold i; split <;> omega) (by unfold j; split <;> omega)
  have p (z : Int) (v : Bool) : odd' (2*z + (if v then 1 else 0)) = v := by
    cases v <;> simp [odd'] <;> omega
  rw [active,show odd' i = a from p _ _,show odd' j = b from p _ _] at e
  exact faithful a b _ _ e

/-- Starting at each of the four possible phases, the projected blocks
give commuting diagrams. If every projection lost a pair of symbols, the
comparison rule in the extended alphabet would collapse every pair in each
projection. Together the four phases recover the entire original block. -/
theorem cross (hn : 0 < n) (fn : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Simulates (VN rule) (VN fn) := by
  obtain ⟨φ,hw,hg,inj,run⟩ := compact_vn_exact (Nat.succ_pos n) (extend fn)
  let G := 21 * period (n+1)
  let w := (13 : Int) * ↑(half (n+1))
  change 0 < w at hw
  have even : 2 ∣ w := by unfold w half; omega
  have four : 4 ∣ G := by unfold G period; omega
  have step (t : Nat) (c : Config (Fin (n+1))) :
      iter (VN rule).step G (enc (2*w) (draw φ t) c) =
      enc (2*w) (draw φ t) ((VN (extend fn)).step c) := by
    rw [← layout hw even φ t 0 (by decide) c, Nat.add_zero, many]
    rw [show G = 21 * period (n+1) by rfl, run]
    exact layout hw even φ t G four _
  have good : ∃ t, BlockInjective (2*w) (fun z : Fin n => draw φ t z.castSucc) := by
    apply Classical.byContradiction
    intro none
    simp only [not_exists] at none
    have n2 : 1 < n := by
      apply Classical.byContradiction
      intro z
      apply none 0
      intro a b _
      omega
    let a : Fin n := ⟨0,hn⟩
    let b : Fin n := ⟨1,n2⟩
    have ab : a.castSucc = b.castSucc := by
      apply inj
      intro x y hx hx' hy hy'
      change x < w at hx'
      change y < w at hy'
      apply recover x y
      intro t i j hi hj
      have e := collision (step t) (none t) a b i j (by omega) (by omega) (by omega) (by omega)
      simpa only [draw,hi,hj] using e
    exact (show a.castSucc ≠ b.castSucc by simp [a,b]) ab
  obtain ⟨t,ht⟩ := good
  refine ⟨2*w,G,fun z => draw φ t z.castSucc,by omega,hg,ht,?_⟩
  intro c
  have st := step t (normal c)
  rw [extend_normal] at st
  exact st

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
