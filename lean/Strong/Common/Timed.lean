import Host
import HMovie
import Fabric

/-! Any delivered physical path of duration strictly below Q becomes
a reusable component. Offsets may cross an arbitrary number of whole
periods. There are no spurious inputs before the first period. -/
namespace CA.Fabric
open Gate Gate.Assembly Wire
def Q : Nat := 2^176

def elapsed (g t : Nat) : Int := (t:Int)-g
def age (g t : Nat) := ((elapsed g t) % (Q:Int)).toNat
def number (g t : Nat) := elapsed g t / (Q:Int)
def data (g : Nat) (bits : Nat → Bool) (t : Nat) :=
  if 0≤number g t then bits (number g t).toNat else false

def pin (p : Jack) (g : Nat) (bits : Nat → Bool) (t : Nat) :=
  if age g t=0 then draw (onBit (data g bits t) (p.showAt 0)) else empty

theorem high (g t : Nat) : age g t < Q := by
  unfold age Q; omega

theorem at_edge (p : Jack) (g n : Nat) (bs : Nat → Bool) :
    pin p g bs (g+n*Q) = draw (onBit (bs n) (p.showAt 0)) := by
  have a : age g (g+n*Q)=0 := by unfold age elapsed Q; omega
  have b : number g (g+n*Q)=n := by unfold number elapsed Q; omega
  simp [pin,a,data,b]

theorem plus_one (g t : Nat) :
    (age g (t+1)=age g t+1 ∧ number g (t+1)=number g t) ∨
    (age g t+1=Q ∧ age g (t+1)=0) := by
  unfold age elapsed number Q
  unfold elapsed
  omega

theorem exit_pin (p : Jack) (g t n : Nat) (hn : n<Q) (bs : Nat → Bool) :
    pin p (g+n) bs t =
      if age g t=n then draw (onBit (data g bs t) (p.showAt 0)) else empty := by
  have a : age (g+n) t = 0 ↔ age g t=n := by unfold age elapsed Q at *; omega
  by_cases h : age g t=n
  · have b : number (g+n) t=number g t := by
      unfold age number elapsed Q at *; omega
    simp only [pin,if_pos (a.mpr h),if_pos h,data,b]
  · rw [pin,if_neg (mt a.mp h),if_neg h]

theorem periodic {a : Link} (h : Works a) (k : Nat) :
    a.quiet (2*(k:Int)) = a.quiet 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    unfold Link.quiet at *
    rw [h.period,ih]

structure Trip where
  l : Link
  src : Jack
  dst : Jack
  n : Nat
  proof : Delivers l src dst n
  pos : 0<n
  short : n<Q
  g : Nat
  bs : Nat → Bool

namespace Trip
variable (a : Trip)
def core (t : Nat) :=
  if 0<age a.g t ∧ age a.g t<a.n then
    a.l.frame (data a.g a.bs t) (age a.g t)
  else a.l.quiet (age a.g t)
def receive := pin a.src a.g a.bs
def emit := pin a.dst (a.g+a.n) a.bs
def during (t : Nat) := a.l.frame (data a.g a.bs t) (age a.g t)

theorem left (t : Nat) : join (a.core t) (a.receive t) =
    if age a.g t<a.n then a.during t else a.l.quiet (age a.g t) := by
  have h := a.pos
  by_cases b : age a.g t=0
  · unfold core receive pin during
    simp only [b,if_pos h,
      a.proof.initial,union_draw]
    rfl
  · funext x y
    simp [core,receive,pin,b,show 0<age a.g t by omega,join,empty,during]

theorem right (t : Nat) : join (a.core t) (a.emit t) =
    if 0<age a.g t ∧ age a.g t≤a.n then a.during t else a.l.quiet (age a.g t) := by
  rw [emit,exit_pin _ _ _ _ a.short]
  have h := a.pos
  by_cases b : age a.g t=a.n
  · unfold core during
    simp only [b,h,Nat.lt_irrefl,true_and,ite_false,Nat.le_refl,ite_true,
      a.proof.final,union_draw]
    rfl
  · funext x y
    simp only [core,if_neg b,join,empty,Bool.or_false,during]
    split <;> split <;> first | rfl | omega

theorem step (t : Nat) : run hostRule 2 (join (a.core t) (a.receive t)) =
    join (a.core (t+1)) (a.emit (t+1)) := by
  rw [a.left,a.right]
  have h := a.short
  rcases plus_one a.g t with ⟨ht,hb⟩|⟨ht,hb⟩
  · by_cases act : age a.g t<a.n
    · rw [if_pos act,if_pos (by omega)]
      unfold during data
      rw [ht,hb]
      exact (a.l.slice _ _).transition
    rw [if_neg act,if_neg (by omega),ht,Int.natCast_succ]
    exact a.proof.checked.resting _
  · rw [if_neg (by omega),if_neg (by omega),a.proof.checked.resting]
    rw [hb,Int.natCast_zero,show (age a.g t:Int)+1=2*((2^175:Nat):Int) by unfold Q at ht; omega]
    exact periodic a.proof.checked _

theorem finite : Bounded (join (a.core 0) (a.receive 0)) := by
  rw [a.left]
  split
  · exact (a.l.slice _ _).finite
  · exact drawn _

def part : Part hostRule where
  body := a.core
  receive := a.receive
  emit := a.emit
  finite := a.finite
  step := a.step

theorem bounds (t : Nat) (p : Point) (h : front a.part t p.1 p.2 = true) :
    a.l.fixed p ∨ age a.g t<a.n ∧ a.l.moving (age a.g t) p := by
  change join (a.core t) (a.receive t) _ _ = _ at h
  rw [a.left] at h
  split at h
  · rename_i active
    rcases a.proof.inside _ _ (Nat.le_of_lt active) p h with s|s
    · exact .inl s
    · exact .inr ⟨active,s⟩
  · exact .inl (a.proof.fixed p ⟨_,h⟩)

end Trip
#print axioms Trip.step
#print axioms Trip.bounds
end CA.Fabric

namespace CA.Fabric
open Gate Gate.Assembly Wire

theorem pin_unique (p : Jack) (g : Nat) (bs : Nat → Bool) (t : Nat)
    (h : ∀ j, t ≠ g+j*Q ∨ bs j=false) : pin p g bs t=empty := by
  unfold pin
  split
  · rename_i e
    have z : data g bs t = false := by
      unfold data
      split
      · rename_i b
        rcases h (number g t).toNat with u|u
        · unfold age number elapsed Q at *
          omega
        · exact u
      · rfl
    rw [z]
    funext x y
    simp [draw,onBit,empty]
  · rfl

/-- A wire ending exactly where the next one starts is a literal
connection, independent of either quiet phase or the number of epochs. -/
theorem hand (a b : Trip) (p : a.dst=b.src)
    (t : a.g+a.n=b.g) (bits : a.bs=b.bs) :
    a.part.emit = b.part.receive := by
  change pin a.dst (a.g+a.n) a.bs = pin b.src b.g b.bs
  rw [p,t,bits]

def uses (a : Trip) (x : Point) :=
  ∃ i : Nat, i < a.n ∧ a.l.moving i x

def fits (a : Trip) (u : Trunk.Route) (start : Nat) : Prop :=
  start + u.phase*Trunk.pitch ≤ a.g ∧
  a.g + a.n ≤ start + u.phase*Trunk.pitch + u.cost

/-- The proof of availability of the actual, physical active part of
a directed route reduces to the two endpoint inequalities. -/
theorem assign (a : Trip) (u : Trunk.Route) (start : Nat) (good : u.good=true)
    (timing : fits a u start) :
    Inside a.part ⟨a.l.fixed,uses a,u⟩ start := by
  refine ⟨good,?_⟩
  intro t x y h
  rcases a.bounds t (x,y) h with s|⟨s,m⟩
  · exact .inl s
  right
  refine ⟨⟨_,s,m⟩,number a.g t,?_⟩
  change (number a.g t * (Trunk.period:Int) + u.phase*(Trunk.pitch:Int) ≤
           (t:Int)-start ∧
          (t:Int)-start ≤ number a.g t*(Trunk.period:Int)+u.phase*(Trunk.pitch:Int)+u.cost)
  have eq : Trunk.period=Q := by decide +kernel
  rw [eq]
  unfold fits at timing
  unfold age number elapsed Q at *
  simp only [←Int.natCast_mul]
  omega

theorem interleaved (a b : Trip) (u v : Trunk.Route) (start : Nat)
    (hu : u.good=true) (hv : v.good=true) (ne : u.phase ≠ v.phase)
    (ta : fits a u start) (tb : fits b v start)
    (ss : Far a.l.fixed b.l.fixed)
    (fs : Far (uses a) b.l.fixed)
    (sf : Far a.l.fixed (uses b)) : Apart a.part b.part :=
  protect (assign a u start hu ta) (assign b v start hv tb) ⟨ss,fs,sf,ne⟩

#print axioms hand
#print axioms assign
#print axioms interleaved
end CA.Fabric
