import AffineRules
import GridCarry

/-! Exact spacetime support for the two disjunctions and their colour
exchanges. The empty and stationary move sets cover the pointwise rules. -/
namespace CA.Walk
open GridCarry

inductive Kind where
  | closed | neighbours | stationary | empty
  deriving DecidableEq

def cross : List V := [⟨1,0,1⟩, ⟨-1,0,1⟩, ⟨0,1,1⟩, ⟨0,-1,1⟩]

def moves : Kind → List V
  | .neighbours => cross
  | .closed => ⟨0,0,1⟩ :: cross
  | .stationary => [⟨0,0,1⟩]
  | .empty => []

def Reach (k : Kind) (x y t : Int) : Prop :=
  match k with
  | .closed => (x.natAbs : Int) + y.natAbs ≤ t
  | .neighbours => (x.natAbs : Int) + y.natAbs ≤ t ∧ (t-x-y)%2 = 0
  | .stationary => x = 0 ∧ y = 0 ∧ 0 ≤ t
  | .empty => x = 0 ∧ y = 0 ∧ t = 0

private theorem cons_at (v : V) (vs : List V) (x y t : Int) :
    Span (v::vs) ⟨x,y,t⟩ ↔ ∃ n : Nat,
      Span vs ⟨x-n*v.x,y-n*v.y,t-n*v.t⟩ := by
  rw [cons]
  constructor
  · rintro ⟨n,⟨a,b,c⟩,hr,e⟩
    simp only [shift,V.mk.injEq] at e
    refine ⟨n,?_⟩
    rwa [show x-n*v.x = a by omega, show y-n*v.y = b by omega, show t-n*v.t = c by omega]
  · rintro ⟨n,hr⟩
    exact ⟨n,_,hr,by simp only [shift,V.mk.injEq]; omega⟩

private theorem nil_at (x y t : Int) :
    Span [] ⟨x,y,t⟩ ↔ x = 0 ∧ y = 0 ∧ t = 0 := by
  simp [Span,Rep,zero]

private theorem cross_span (x y t : Int) :
    Span (moves .neighbours) ⟨x,y,t⟩ ↔ Reach .neighbours x y t := by
  simp only [moves,cross,cons_at,nil_at,Int.mul_one,Int.mul_neg,Int.mul_zero,
    Int.sub_zero,Int.sub_neg,Reach]
  constructor
  · rintro ⟨e,w,n,s,h⟩
    omega
  · rintro ⟨le,par⟩
    let a := ((t-x.natAbs-y.natAbs)/2).toNat
    refine ⟨x.toNat+a,(-x).toNat+a,y.toNat,(-y).toNat,?_⟩
    dsimp [a]
    omega

theorem span_iff (k : Kind) (x y t : Int) :
    Span (moves k) ⟨x,y,t⟩ ↔ Reach k x y t := by
  cases k with
  | neighbours => exact cross_span ..
  | closed =>
    change Span (⟨0,0,1⟩ :: moves .neighbours) _ ↔ _
    rw [cons_at]
    simp only [Int.mul_zero,Int.sub_zero,Int.mul_one,cross_span,Reach]
    constructor
    · rintro ⟨a,le,_⟩; omega
    · intro le
      exact ⟨(t-x.natAbs-y.natAbs).toNat,by omega,by omega⟩
  | stationary =>
    simp only [moves,cons_at,nil_at,Int.mul_zero,Int.sub_zero,Int.mul_one,Reach]
    exact ⟨by rintro ⟨a,h⟩; omega,fun h => ⟨t.toNat,by omega⟩⟩
  | empty => exact nil_at ..

theorem digit_bounds (k : Kind) : ∀ d ∈ GridCarry.digits (moves k),
    -1 ≤ d.x ∧ d.x ≤ 1 ∧ -1 ≤ d.y ∧ d.y ≤ 1 ∧ 0 ≤ d.t ∧ d.t ≤ 5 := by
  cases k <;> decide +kernel

def Hit (k : Kind) (c : Config Bool) (x y t : Int) : Prop :=
  ∃ d : V, Span (moves k) d ∧ d.t = t ∧ c (x+d.x) (y+d.y) = true

theorem hit_iff (k : Kind) (c : Config Bool) (x y t : Int) :
    Hit k c x y t ↔ ∃ u v, Reach k (u-x) (v-y) t ∧ c u v = true := by
  constructor
  · rintro ⟨⟨a,b,s⟩,h,rfl,hc⟩
    exact ⟨x+a,y+b,by rw [show x+a-x=a by omega, show y+b-y=b by omega]; exact (span_iff ..).mp h,hc⟩
  · rintro ⟨u,v,hr,hc⟩
    exact ⟨⟨u-x,v-y,t⟩,(span_iff ..).mpr hr,rfl,by dsimp; rwa [show x+(u-x)=u by omega, show y+(v-y)=v by omega]⟩

theorem at_zero {k : Kind} {d : V} (hr : Span (moves k) d) (ht : d.t ≤ 0) : d = zero := by
  obtain ⟨x,y,t⟩ := d
  have h := (span_iff ..).mp hr
  cases k <;> simp only [Reach] at h <;> simp only [zero,V.mk.injEq] <;> dsimp at ht <;> omega

private def combine (k : Kind) (a u r d l : Bool) : Bool :=
  match k with
  | .empty => false
  | .stationary => a
  | .neighbours => u || r || d || l
  | .closed => a || u || r || d || l

def rules : List Nat := [4094,2048,4030,2080,0,4095,4032,63]

def kind (n : Nat) : Kind :=
  if n = 4094 ∨ n = 2048 then .closed else
  if n = 4030 ∨ n = 2080 then .neighbours else
  if n = 0 ∨ n = 4095 then .empty else .stationary

/-- The spreading colour for a conjunction is false. For a constant it
is the colour that disappears at the first tick. -/
def active (n : Nat) : Bool := !(n == 2048 || n == 2080 || n == 4095)

def want (flip b : Bool) (t : Nat) := b ^^ (flip && decide (t%2 = 1))

private theorem local_rule : ∀ n ∈ rules, ∀ a u r d l : Bool,
    ((Rule.ofNat n).next a u r d l == active n) =
      (combine (kind n) (a == active n) (u == active n) (r == active n)
        (d == active n) (l == active n) ^^ (n == 63)) := by
  decide +kernel

private theorem expand (k : Kind) (u v x y : Int) (t : Nat) :
    Reach k (u-x) (v-y) (t+1) ↔ ∃ d ∈ moves k,
      Reach k (u-(x+d.x)) (v-(y+d.y)) t := by
  cases k <;> simp [moves,cross,Reach] <;> omega

private theorem step_hit (k : Kind) (c : Config Bool) (x y : Int) (t : Nat) :
    Hit k c x y (t+1) ↔ ∃ d ∈ moves k, Hit k c (x+d.x) (y+d.y) t := by
  simp only [hit_iff]
  constructor
  · rintro ⟨u,v,hr,hc⟩
    obtain ⟨d,hd,hh⟩ := (expand ..).mp hr
    exact ⟨d,hd,u,v,hh,hc⟩
  · rintro ⟨d,hd,u,v,hr,hc⟩
    exact ⟨u,v,(expand ..).mpr ⟨d,hd,hr⟩,hc⟩

private theorem hit_zero (k : Kind) (c : Config Bool) (x y : Int) :
    Hit k c x y 0 ↔ c x y = true := by
  constructor
  · rintro ⟨d,hd,ht,hc⟩
    simpa [at_zero hd (by omega),zero] using hc
  · intro h
    exact ⟨zero,⟨0,trivial_rep _⟩,rfl,by simpa [zero] using h⟩

theorem colour {n : Nat} (hn : n ∈ rules) (c : Config Bool) (x y : Int) (t : Nat) (b : Bool) :
    iter (Rule.ofNat n).ca.step t c x y = b ↔
    (Hit (kind n) (fun u v => c u v == active n) x y t ↔ want (n == 63) (b == active n) t = true) := by
  let live := fun u v => c u v == active n
  have run (t : Nat) (x y : Int) :
      Hit (kind n) live x y t ↔
        want (n == 63) (iter (Rule.ofNat n).ca.step t c x y == active n) t = true := by
    induction t generalizing x y with
    | zero => simp [hit_zero,want,iter,live]
    | succ t ih =>
      rw [Int.natCast_succ,step_hit,iter_add _ t 1]
      simp only [iter,Rule.step_eq,local_rule n hn]
      by_cases neg : n = 63
      · subst n
        simp [kind,moves,combine,want] at ih ⊢
        specialize ih x y
        cases h : (iter (Rule.ofNat 63).ca.step t c x y == active 63) <;>
          simp [active] at h
          <;> simp_all [active] <;> omega
      · have no : (n == 63) = false := by simp [neg]
        simp only [no,want,Bool.false_and,Bool.xor_false] at ih ⊢
        cases hk : kind n <;> rw [hk] at ih <;> simp [moves,cross,combine,ih,Int.sub_eq_add_neg,or_assoc,or_left_comm,or_comm]
  rw [run]
  cases (iter (Rule.ofNat n).ca.step t c x y) <;> cases b <;> cases active n <;>
    cases (n == 63) <;> simp [want] <;> omega

/-- The distance test on the full plane. Rules 4030 and 2080 here
are Wolfram 4092 and 2304, the two rules without waiting. -/
theorem spreading_iff {n : Nat} (hn : n ∈ [4094,2048,4030,2080])
    (c : Config Bool) (x y : Int) (t : Nat) :
    iter (Rule.ofNat n).ca.step t c x y = active n ↔
    ∃ u v, c u v = active n ∧
      (u-x).natAbs + (v-y).natAbs ≤ t ∧
      (kind n = .neighbours → ((u-x).natAbs + (v-y).natAbs)%2 = t%2) := by
  have facts : ∀ m ∈ [4094,2048,4030,2080], m ∈ rules ∧ (m == 63) = false ∧
      (kind m = .closed ∨ kind m = .neighbours) := by decide +kernel
  obtain ⟨hr,neg,modes⟩ := facts n hn
  rw [colour hr,neg]
  simp only [BEq.rfl,want,Bool.false_and,Bool.xor_false,iff_true,hit_iff,beq_iff_eq]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  by_cases bit : c u v = active n
  · rcases modes with e|e <;> simp [e,Reach,bit] <;> omega
  · simp [bit]

/-- A single cell of the spreading colour affects the frontier at every
time, however far it lies from the initial change. -/
theorem frontier {n : Nat} (hn : n ∈ [4094,2048,4030,2080]) (t : Nat) :
    iter (Rule.ofNat n).ca.step t (FiniteOrbit.start (!(active n)) [(0,0)]) t 0 = active n ∧
    iter (Rule.ofNat n).ca.step t (fun _ _ => !(active n)) t 0 ≠ active n := by
  constructor
  · apply (spreading_iff hn ..).mpr
    exact ⟨0,0,by simp [FiniteOrbit.start],by omega,by omega⟩
  · intro eq
    obtain ⟨u,v,bit,_,_⟩ := (spreading_iff hn ..).mp eq
    cases active n <;> simp_all

end CA.Walk
