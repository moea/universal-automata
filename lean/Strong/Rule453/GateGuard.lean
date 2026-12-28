import HCompiler
import GateAggregate

/-! Checking a physical trip against all controller stations in constant
time per code instruction. In the translated drawing the station centres
have y-difference 207. Only short incident straight rays can enter
a station's active diamond. We check their phases there. -/
namespace CA.Gate.Node.Guard
open Assembly Fabric Fabric.Path Wire Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def pitchX : Int := 120 * 2^132
def column (i : Nat) : Int := 5 + pitchX * ((i:Int)-1)
def time (i : Index) := (entry i).1 * Trunk.pitch

theorem center (a : Run) (i : Index) :
    let p := ((cell i).station a.s).p
    column i.val ≤ p.1+p.2 ∧ p.1+p.2 ≤ column i.val+1 ∧
    207 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 207 := by
  simp only [Cell.station,Cell.p,Row.label,position,translate,column,S,
    Int.natCast_pow]
  cases (cell i).kind <;> simp only [pitchX] <;> omega

theorem timing (a : Run) (i : Index) : ((cell i).station a.s).offset = time i := by
  change (cell i).slot * Trunk.pitch = (entry i).1 * Trunk.pitch
  congr 1
  unfold cell model
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

structure Box where
  l : Int
  r : Int
  b : Int
  t : Int

def Box.has (w : Box) (p : Point) := w.l ≤ p.1+p.2 ∧ p.1+p.2 ≤ w.r ∧
  w.b ≤ p.1-p.2 ∧ p.1-p.2 ≤ w.t

def Box.near (w : Box) (x r : Int) :=
  w.l ≤ x+r ∧ x ≤ w.r+r ∧ w.b ≤ 207+r ∧ 207-r ≤ w.t

def Box.dark (w : Box) := decide (w.l > 0 ∨ w.r < 0 ∨ w.b > 0 ∨ w.t < 0)

def Box.leftIndex (w : Box) : Nat :=
  ((w.l-5-352+pitchX-1)/pitchX + 1).toNat

theorem first (w : Box) (i : Index) (h : w.near (column i.val) 352) :
    w.leftIndex ≤ i.val := by
  simp only [Box.near,column,Box.leftIndex,pitchX] at *
  omega

theorem next (w : Box) (i : Index) (h : w.near (column i.val) 352)
    (b : w.r+352 < column (w.leftIndex+1)) : i.val = w.leftIndex := by
  have lo := first _ _ h
  simp only [Box.near,column,pitchX,Int.natCast_add,Int.natCast_one] at h b
  omega

def incident (g d : Nat) (c : Code) : Bool :=
  match c with
  | .line n => decide (n+256 ≤ Node.Q ∧
      ((g+n+112)%Node.Q = d ∨ g%Node.Q = d+144))
  | _ => false

def allowed (w : Box) (g : Nat) (c : Code) : Bool :=
  if w.b > 207+352 ∨ w.t < 207-352 then true
  else if hi : w.leftIndex < 1292 then
    let x := column w.leftIndex
    if w.r+352 < x then true
    else decide (w.r+352 < column (w.leftIndex+1) ∧
      (w.l > x+96 ∨ w.r+96 < x ∨ w.b > 207+96 ∨ w.t < 207-96)) &&
      incident g (time ⟨w.leftIndex,hi⟩) c
  else true

theorem allowed_near (w : Box) (g : Nat) (c : Code) (i : Index)
    (ok : allowed w g c = true) (h : w.near (column i.val) 352) :
    ¬ w.near (column i.val) 96 ∧ incident g (time i) c = true := by
  have lo := first _ _ h
  have hi : w.leftIndex < 1292 := Nat.lt_of_le_of_lt lo i.isLt
  have y : ¬(w.b > 207+352 ∨ w.t < 207-352) := by unfold Box.near at h; omega
  simp only [allowed,y,ite_false,hi,dite_true] at ok
  split at ok
  · rename_i ex
    simp only [Box.near,column,pitchX] at h ex
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have e : i = ⟨w.leftIndex,hi⟩ := Fin.ext (next _ _ h ok.1.1)
  rw [e]
  exact ⟨by intro x; unfold Box.near at x; simp only at x; omega,ok.2⟩

def lineBox (p q : Point) : Box :=
  ⟨min (p.1+p.2) (q.1+q.2)-11,max (p.1+p.2) (q.1+q.2)+11,
   min (p.1-p.2) (q.1-q.2)-11,max (p.1-p.2) (q.1-q.2)+11⟩

def shelter (p : Point) : Box :=
  ⟨p.1+p.2-2^106,p.1+p.2+2^106,p.1-p.2-2^106,p.1-p.2+2^106⟩

def region (a : Anchor) : Code → Box
  | .line n => lineBox a.p (alongLine a.p a.m n)
  | _ => shelter a.p

theorem straight (a : Anchor) (bits : Nat → Bool) (n : Nat)
    (h : (Code.line n).ok=true) (t : Nat) (z : Point)
    (e : front (make a bits (.line n) h).part t z.1 z.2 = true) :
    age a.g t < n ∧ (region a (.line n)).has z := by
  rcases (make a bits (.line n) h).bounds t z e with k|⟨u,k⟩
  · exact False.elim k
  have ht : age a.g t < n := u
  change 0 ≤ (age a.g t:Int) ∧ (age a.g t:Int) ≤ n ∧
    Close 11 (alongLine a.p a.m (age a.g t)) z at k
  refine ⟨ht,?_⟩
  cases hm : a.m <;>
    simp only [region,Box.has,lineBox,alongLine,Frame.act,Close,hm] at k ⊢ <;> omega

theorem smaller (a : Anchor) (z : Point) (h :
    -(2^106) ≤ ahead (Fabric.input a.p a.m) z ∧
      ahead (Fabric.input a.p a.m) z ≤ 2^106 ∧
    -(2^106) ≤ across (Fabric.input a.p a.m) z ∧
      across (Fabric.input a.p a.m) z ≤ 2^106) : (shelter a.p).has z := by
  cases hm : a.m <;>
    simp only [Box.has,shelter,Fabric.input,ahead,across,forward,lateral,Frame.inv,
      Frame.act,hm] at h ⊢ <;> omega

theorem within (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (t : Nat) (z : Point)
    (e : front (make a bits c h).part t z.1 z.2 = true) :
    (region a c).has z := by
  cases c with
  | line n => exact (straight _ _ _ h t _ e).2
  | turn s u =>
    have l := (corner_box a.p a.m a.g bits s u).front t z e
    change -11 ≤ ahead (Fabric.input a.p a.m) z ∧
      ahead (Fabric.input a.p a.m) z ≤ _ ∧
      _ ≤ across (Fabric.input a.p a.m) z ∧
      across (Fabric.input a.p a.m) z ≤ _ at l
    apply smaller
    split at l <;> split at l <;> omega
  | pack d =>
    have l := (packed_box a.p a.m a.g bits d (budget h)).front t z e
    change -11 ≤ ahead (Fabric.input a.p a.m) z ∧
      ahead (Fabric.input a.p a.m) z ≤ _ ∧
      _ ≤ across (Fabric.input a.p a.m) z ∧
      across (Fabric.input a.p a.m) z ≤ _ at l
    apply smaller
    simp only [packedSpan,span,Trunk.count,Int.natCast_pow] at l
    omega
end CA.Gate.Node.Guard

namespace CA.Gate.Node.Guard
open Assembly Fabric Fabric.Path Wire Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def codePass (a : Anchor) (c : Code) : Bool :=
  let w := region a c
  w.dark && allowed w a.g c

def loop : Anchor → List Code → Bool
  | _, [] => true
  | a, c::cs => codePass a c && loop (advance a c) cs

def pass (s : Span) := loop s.start s.code

theorem waiting (d g n t : Nat) (hi : d+256 < Node.Q)
    (act : age g t < n) (ok : incident g d (.line n) = true) :
    256 ≤ (t+Node.Q+112-d)%Node.Q := by
  have inc : n+256 ≤ Node.Q ∧
      ((g+n+112)%Node.Q = d ∨ g%Node.Q = d+144) := of_decide_eq_true ok
  clear ok
  simp only [Node.Q,Fabric.Q,age,elapsed] at *
  rcases inc with ⟨ha,hd|hd⟩ <;> omega

theorem occupied (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (t : Nat) (z : Point)
    (hit : front (make a bits c h).part t z.1 z.2 = true)
    (d : Nat) (hi : d + 256 < Node.Q) (ok : incident a.g d c = true) :
    256 ≤ (t+Node.Q+112-d)%Node.Q := by
  cases c with
  | pack d => exact False.elim (Bool.false_ne_true ok)
  | turn s z => exact False.elim (Bool.false_ne_true ok)
  | line n => exact waiting _ _ _ _ hi (straight a bits n h t z hit).1 ok

theorem nearby (x : Int) (p q z : Point) (a : Box) (r : Int)
    (hc : x ≤ p.1+p.2 ∧ p.1+p.2 ≤ x+1 ∧ 207 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 207)
    (hit : a.has z) (sc : Close r p q) (coll : Close 4 q z) (u : Int) (le : r+8 ≤ u) :
    a.near x u := by
  simp only [Close,Box.has,Box.near] at *
  omega

theorem idle_small (w : Station) (t : Nat)
    (d : Nat) (eq : w.offset = d) (idle : 256 ≤ (t+Node.Q+112-d)%Node.Q)
    : w.startAt t = w.body (w.phase t) := by
  have h : ¬ w.phase t < 256 := by
    unfold Station.phase Station.count
    rw [eq]
    exact Nat.not_lt.mpr idle
  rw [Station.left]
  simp only [h,ite_false]

theorem guard_at (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (ok : codePass a c = true)
    (i : Index) (w : Station)
    (hc : column i.val ≤ w.p.1+w.p.2 ∧ w.p.1+w.p.2 ≤ column i.val+1 ∧
      207 ≤ w.p.1-w.p.2 ∧ w.p.1-w.p.2 ≤ 207)
    (eq : w.offset = time i) (hi : w.offset + 256 < Node.Q) (t : Nat) :
    SeparateAt 4 (w.startAt t) (front (make a bits c h).part t) := by
  intro x y gate u v hit coll
  have ha := within a bits c h t (u,v) hit
  have hw := w.bound t x y gate
  have close := nearby _ _ _ _ _ _ hc ha hw coll 352 (by decide)
  have check := allowed_near _ _ _ _ (Bool.and_eq_true _ _ |>.mp ok).2 close
  have hi' : time i + 256 < Node.Q := by rw [←eq]; exact hi
  have busy := occupied a bits c h t (u,v) hit (time i) hi' check.2
  have idle := idle_small w t (time i) eq busy
  have atRest := congrFun (congrFun idle x) y
  have lit : w.body (w.phase t) x y = true := atRest.symm.trans gate
  have small := w.body_small (w.phase t) x y lit
  exact check.1 (nearby _ _ _ _ _ _ hc ha small coll 96 (by decide))

theorem guard (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (ok : codePass a c = true)
    (r : Run) (i : Index) :
    Apart (Row.part r i) (make a bits c h).part := by
  intro t
  rw [Row.scene]
  exact guard_at _ _ _ _ ok i ((cell i).station r.s) (center r i) (timing r i)
    (Row.valid i).1 t

def Protects (p : Part 453) : Prop :=
    (∀ r : Run, ∀ i : Index, Apart (Row.part r i) p) ∧
    (∀ t, front p t 0 0 = false)

theorem protect (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (ok : codePass a c = true) :
    Protects (make a bits c h).part := by
  refine ⟨guard _ _ _ _ ok,?_⟩
  intro t
  cases lit : front (make a bits c h).part t 0 0 with
  | false => rfl
  | true =>
    have now := within _ _ _ h t (0,0) lit
    simp only [codePass,Box.dark,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [Box.has] at now
    omega

theorem compile_protected (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs = true) (ok : loop a cs = true)
    (v : Trip) (hv : v ∈ compile a bits r cs h) : Protects v.part := by
  induction cs generalizing a r with
  | nil => simp [compile] at hv
  | cons c cs ih =>
    simp only [loop,Bool.and_eq_true] at ok
    rw [compile,List.mem_cons] at hv
    rcases hv with rfl|tail
    · exact protect _ _ _ _ ok.1
    · exact ih _ _ _ ok.2 tail

theorem safe (s : Span) (h : s.check=true) (ok : pass s = true)
    (bits : Nat → Bool) (v : Trip) (hv : v ∈ s.trips h bits) : Protects v.part :=
  compile_protected _ _ _ _ _ ok _ hv

#print axioms waiting
#print axioms guard
#print axioms safe
end CA.Gate.Node.Guard
