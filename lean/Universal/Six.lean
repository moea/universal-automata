import Universal.Checker

/-! A six-state, nearest-neighbour simulator for the projected street. -/
namespace CA.SmallStreet.Six
open Checker

abbrev Site := Planar × Bool

/-- The program bit is the low bit, with one denoting a pass.
The other coordinate uses three colours. -/
def label (pass : Bool) (v : Nat) : Fin 6 :=
  ⟨(2*v+pass.toNat) % 6, Nat.mod_lt _ (by decide)⟩

def idle (diag : Bool) : Nat := if diag then 0 else 2

def colour (i j : Bool) (s : Site) : Fin 6 :=
  label (s.1 == .pass)
    (if s.2 then (if i then idle (i != j) else 1) else idle (i == j))

def tag (a : Fin 6) := a.val / 2
def pass (a : Fin 6) := a.val % 2 == 1

/-- Neighbours of a sending site are all idle and have the same colour.
At a receiving site, any altered horizontal or vertical neighbour gives
the column parity. The site itself gives the diagonal. -/
def rule (o w e u d : Fin 6) : Fin 6 :=
  let flat := (tag w == tag e && tag w == tag u && tag w == tag d)
  if flat && tag w != 1 then
    label (pass o) (if tag w == 0 then 2 else 0)
  else
    let diag := tag o == 0
    let i := !(tag w == tag o || tag e == tag o || tag u == 1 || tag d == 1)
    let j := if diag then i else !i
    let h := if j then e else w
    let v := if i then d else u
    let main := if diag then h else v
    let other := if diag then v else h
    let a := tag main != idle (!diag)
    let b := tag other != idle (!diag) && !pass other
    let bit := if pass o then b else (a && !b)
    colour i j (if pass o then .pass else .gate, bit)

private theorem pass_label (p : Bool) (v : Nat) : pass (label p v) = p := by
  cases p <;> simp [pass,label] <;> omega

/-- The program is fixed even away from the encoded configurations. -/
theorem fixed (o w e u d : Fin 6) : pass (rule o w e u d) = pass o := by
  unfold rule
  dsimp only
  split
  · exact pass_label _ _
  · unfold colour
    rw [pass_label]
    cases pass o <;> rfl

def masked (q i j : Bool) (s : Site) : Site :=
  if (i == j) = q then s else (s.1, false)

def display (i j : Bool) (s : Site) : Tile Planar :=
  expand (fun _ _ => s) i j

def read (i j : Bool) (t : Tile Planar) : Site :=
  (t.kind, if i == j then t.v else t.h)

def ok (q i j : Bool) (o w e u d : Site) : Prop :=
  let c := masked q i j o
  let l := masked q (!i) j w
  let r := masked q (!i) j e
  let a := masked q i (!j) u
  let b := masked q i (!j) d
  rule (colour i j c) (colour (!i) j l) (colour (!i) j r) (colour i (!j) a) (colour i (!j) b) =
    colour i j (read i j (tileOut Planar.out (i == j) c.1
       (display (!i) j (if j then r else l)).h
       (display i (!j) (if i then b else a)).v))

instance (q i j : Bool) (o w e u d : Site) : Decidable (ok q i j o w e u d) := by
  unfold ok
  dsimp only
  infer_instance

local instance decSites (p : Site → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff ((p (.pass,false) ∧ p (.pass,true)) ∧ (p (.gate,false) ∧ p (.gate,true))) (by
    constructor
    · intro h x
      rcases x with ⟨(_|_),(_|_)⟩ <;> exact (by first | exact h.1.1 | exact h.1.2 | exact h.2.1 | exact h.2.2)
    · intro h
      exact ⟨⟨h _,h _⟩,⟨h _,h _⟩⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid : ∀ q i j o w e u d, ok q i j o w e u d := by decide +kernel

def get (c : Config Cell) (x y : Int) : Site :=
  c (x/2) (y/2) (odd' x) (odd' y)

def field (c : Config Cell) : Config (Fin 6) :=
  fun x y => colour (odd' x) (odd' y) (get c x y)

theorem get_mask (q : Bool) (c : Config Cell) (x y : Int) :
    get (forget q (view q c)) x y = masked q (odd' x) (odd' y) (get c x y) := rfl

private theorem odd_prev (x : Int) : odd' (x-1) = !odd' x := by
  have h := odd_succ (x-1)
  rw [Int.sub_add_cancel] at h
  simp [h]

theorem get_step (c : Config Cell) (x y : Int) :
    let i := odd' x
    let j := odd' y
    get (small.step c) x y = read i j
      (tileOut Planar.out (i == j) (get c x y).1
        (display (!i) j (if j then get c (x+1) y else get c (x-1) y)).h
        (display i (!j) (if i then get c x (y+1) else get c x (y-1))).v) := by
  dsimp only
  have divp (z : Int) : (z+1)/2 = if odd' z then z/2+1 else z/2 := by
    simp only [odd',beq_iff_eq]
    split <;> omega
  have divm (z : Int) : (z-1)/2 = if odd' z then z/2 else z/2-1 := by
    simp only [odd',beq_iff_eq]
    split <;> omega
  rw [← localV_step]
  simp only [get, VN_step, divp, divm, odd_succ, odd_prev]
  have kind (s : Cell) (i j : Bool) : (expand s i j).kind = (s i j).1 := by
    unfold expand
    generalize s i j = t
    rcases t with ⟨(_|_), b⟩ <;> cases i <;> cases j <;> rfl
  cases odd' x <;> cases odd' y <;>
    simp only [localV,pack,quadRule,kind] <;> rfl

theorem one (q : Bool) (c : Config Cell) :
    (VN rule).step (field (forget q (view q c))) = field (small.step (forget q (view q c))) := by
  funext x y
  rw [VN_step]
  simp only [field,get_step,get_mask,odd_prev,odd_succ]
  exact valid q (odd' x) (odd' y) (get c x y) (get c (x-1) y)
    (get c (x+1) y) (get c x (y-1)) (get c x (y+1))

def picture (s : Layer false) (x y : Int) : Fin 6 :=
  colour (odd' x) (odd' y) (s.val (odd' x) (odd' y))

theorem layout (c : Config (Layer false)) :
    enc 2 picture c = field (forget false c) := by
  funext x y
  simp only [enc,picture,field,get,forget,odd',Int.emod_emod]

theorem distinct : BlockInjective 2 picture := by
  have inject (i j : Bool) (a b : Site) : colour i j a = colour i j b → a = b := by
    rcases a with ⟨(_|_),(_|_)⟩ <;> rcases b with ⟨(_|_),(_|_)⟩ <;>
      cases i <;> cases j <;> decide
  intro a b h
  apply Subtype.ext
  funext i j
  apply inject i j
  cases i <;> cases j
  · exact h 0 0 (by decide) (by decide) (by decide) (by decide)
  · exact h 0 1 (by decide) (by decide) (by decide) (by decide)
  · exact h 1 0 (by decide) (by decide) (by decide) (by decide)
  · exact h 1 1 (by decide) (by decide) (by decide) (by decide)

theorem checker : Runs (VN rule).step (VN (layerRule false)).step 2 2 := by
  refine ⟨picture, by decide, by decide, distinct, ?_⟩
  intro c
  have h := one false (forget false c)
  rw [forget_view] at h
  rw [layout, layout, layer_step]
  change (VN rule).step ((VN rule).step _) = _
  rw [h]
  have e := alternate false (forget false c)
  rw [forget_view] at e
  rw [e,one,alternate]
  rfl

theorem simulates : Simulates (VN rule) (VN (layerRule false)) := checker.sim

theorem universal_six : IntrinsicallyUniversal (VN rule) :=
  one_layer.of_simulates simulates

/-- All six-bit words name a checkerboard cell. Together with
`sixBits.dec_enc` this identifies the two alphabets in Appendix B. -/
theorem encode_decode : ∀ z : Fin sixBits.m, sixBits.enc (sixBits.dec z) = z := by
  decide +kernel

/-- Proposition 4 for the numbered checkerboard rule, with the same
two-by-two blocks and two-step delay as for the semantic alphabet. -/
theorem numbered_checker : Runs (VN rule).step (VN rule64).step 2 2 := by
  have read : Runs (VN (layerRule false)).step (VN packed).step 1 1 := by
    refine Runs.cellwise sixBits.dec ?_ 1 (by decide) ?_
    · intro s t eq
      rw [← encode_decode s, eq, encode_decode]
    · intro c
      funext x y
      simp only [iter, VN_step, packed, sixBits.dec_enc]
  exact checker.trans read

#print axioms fixed
#print axioms universal_six
#print axioms numbered_checker

end CA.SmallStreet.Six
