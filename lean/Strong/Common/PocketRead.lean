import GateSystem

/-! Constant-size access to a packed delay of arbitrary length.
The idle support of copy k fits strictly within the strip
1024k ≤ x+y < 1024(k+1), so only one motif must be examined. -/
namespace CA.Gate.Node.System.Fast
open Assembly Wire Fabric
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem mount (q : Rigid) (a : Link) (t x y : Int) :
    (q.place a).quiet t x y =
      a.quiet t (q.pull (x,y)).1 (q.pull (x,y)).2 :=
  pull_draw q (a.idle t) (x,y)

theorem move (l : Int) (a : Link) (t x y : Int) :
    ((diag l).place a).quiet t x y = a.quiet t (x-l) (y-l) :=
  mount _ _ _ _ _

def copiesAt (r : Int) (n : Nat) (i t x y : Int) : Bool :=
  let k := (x+y)/1024
  if n=0 then false
  else if k ≤ 0 then (ordinary i r).quiet t x y
  else if k < n then
    (ordinary 0 r).quiet (t+i-k*(572+2*r)) (x-512*k) (y-512*k)
  else false

theorem copies_eq (r : Int) (lo : 128 ≤ r) (n : Nat) (i : Int)
    (il : 0 ≤ i) (iu : i ≤ 64) (t x y : Int) :
    (copies r n i).quiet t x y = copiesAt r n i t x y := by
  induction n generalizing i t x y with
  | zero => simp [copies,ray,Link.quiet,draw,copiesAt]
  | succ n ih =>
    rw [copies,chain_quiet,join,move]
    have a := ordinary_ok r i r lo (by omega) il iu
    by_cases left : (x+y)/1024 ≤ 0
    · have miss : (copies r n 0).quiet (t-(ordinary i r).duration) (x-512) (y-512) = false := by
        apply Bool.eq_false_iff.mpr
        intro lit
        have b := copies_ok r r lo (by omega) n 0 (by decide) (by decide) (by simp)
        have p := b.start.fixed (x-512,y-512) (b.delivery.enclosed.quiet _ ⟨_,lit⟩)
        unfold west at p
        omega
      simp only [miss,Bool.or_false,copiesAt,Nat.succ_ne_zero,ite_false,if_pos left]
    have miss : (ordinary i r).quiet t x y = false := by
      apply Bool.eq_false_iff.mpr
      intro lit
      have p := a.stop.fixed (x,y) (a.delivery.enclosed.quiet _ ⟨_,lit⟩)
      unfold east at p
      omega
    rw [miss,Bool.false_or,ih 0 (by decide) (by decide)]
    have clock : ((ordinary i r).duration : Int) = 572+2*r-i := by
      rw [a.delivery.clock]
      omega
    simp only [copiesAt,clock,Nat.succ_ne_zero,ite_false,if_neg left]
    have index : (x-512+(y-512))/1024 = (x+y)/1024-1 := by omega
    rw [index]
    split
    · split <;> first | rfl | omega
    split
    · have one : (x+y)/1024 = 1 := by omega
      rw [if_pos (by omega),one,Int.one_mul,Int.mul_one]
      congr 1 <;> omega
    split
    · rw [if_pos (by omega),Int.sub_mul,Int.one_mul]
      congr 1 <;> omega
    rw [if_neg (by omega)]

def runsAt (r : Int) (n m : Nat) (t x y : Int) : Bool :=
  if n=0 then copiesAt r m 64 t x y
  else copiesAt (r+1) n 64 t x y ||
    copiesAt r m 0 (t-((512*(n:Int)-64)+(60*(n:Int)+2*((n:Int)*(r+1)))).toNat)
      (x-512*n) (y-512*n)

theorem runs_eq (r : Int) (lo : 128 ≤ r) (n m : Nat) (t x y : Int) :
    (twoRuns r n m).quiet t x y = runsAt r n m t x y := by
  unfold twoRuns runsAt
  split
  · exact copies_eq r lo m 64 (by decide) (by decide) t x y
  · have clock := (copies_ok (r+1) (r+1) (by omega) (by omega)
        n 64 (by decide) (by decide) (by omega)).delivery.clock
    rw [chain_quiet,join,move,clock,
      copies_eq (r+1) (by omega) n 64 (by decide) (by decide),
      copies_eq r lo m 0 (by decide) (by decide)]

def delayAt (D t x y : Int) :=
  (leading D).quiet t x y ||
    runsAt (Trunk.base D) (Trunk.extra D) (Trunk.count-Trunk.extra D)
      (t-(leading D).duration) (x-512) (y-512)

theorem delay_eq (D : Int) (a : Affordable D) (t x y : Int) :
    (guarded D).quiet t x y = delayAt D t x y := by
  have lo : 128 ≤ Trunk.base D := by
    have low := a.lo
    unfold Trunk.base Trunk.halves HRoute.parity Trunk.count
    unfold Trunk.count at low
    split <;> omega
  rw [guarded,chain_quiet,join,move,runs_eq _ lo]
  rfl

def packedAt (p : Point) (m : Frame) (D t x y : Int) :=
  let q := (startAt p m 64).pull (x,y)
  delayAt D t q.1 q.2

theorem packed_eq (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (D : Int) (a : Affordable D) (t x y : Int) :
    (packedTrip p m g bs D a).l.quiet t x y = packedAt p m D t x y := by
  change ((startAt p m 64).place (guarded D)).quiet t x y = _
  rw [mount,delay_eq D a]
  rfl

#print axioms packed_eq
end CA.Gate.Node.System.Fast
