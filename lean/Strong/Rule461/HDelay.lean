import HPlan
/-! Unbounded two-delay and odd-adjusted physical paths. -/
namespace CA.Wire
open Gate Stage
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

macro "close_path" : tactic => `(tactic| (
  apply validated
  · simp
    repeat' apply And.intro
    all_goals first
      | trivial
      | apply turn_ready
        first | exact checkU | exact checkD | exact checkH | exact checkAdapter
  · simp [Linked,turn,move,port,Stage.entry,Stage.exit,Jack.next,alongLine,
      Rigid.box,Rigid.socket,Rigid.atPoint,u,d,h,adapter,Frame.act,comp] <;> omega
  · simp [List.pairwise_cons,Safe,move,turn]
    repeat' apply And.intro
    all_goals simp [Clears,Outside,Close,port,Jack.next,alongLine,Rigid.box,Rigid.socket,
      Rigid.atPoint,u,d,h,adapter,Frame.act,comp]
    all_goals first
      | omega
      | right; right; intro i hi hj; omega
      | right; intro i hi hj; omega
      | intro i hi hj; omega
  · rfl
  · simp [last,Stage.exit,move,Jack.next,alongLine,port,Frame.act] <;> omega
  · simp [time,u,d,h,adapter] <;> omega))

def evenPath (l r a k b : Int) := Staged
  (move (-l-14) (-l-14) .eye false (l+14).toNat)
  [turn 13 8 .eye u,
   move 2 20 .cw true a.toNat,
   turn (-a-13) (a+34) .cw d,
   move (-a-6) (a+42) .swap false k.toNat,
   turn (-a+k+2) (a+k+55) .swap u,
   move (-a+k+14) (a+k+44) .Y true b.toNat,
   turn (-a+k+b+28) (a+k-b+29) .Y d,
   move (-a+k+b+36) (a+k-b+36) .eye false r.toNat]

theorem evenPath_ok (l r a k b : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (ha : 64 ≤ a) (hk : 139 ≤ k) (hb : 64 ≤ b) :
    Delivers (evenPath l r a k b)
      (port (-l-14) (-l-14) .eye)
      (port (-a+k+b+r+36) (a+k-b+r+36) .eye)
      (l+14+96+a+k+b+r).toNat := by
  unfold evenPath
  close_path

def oddPath (l r a k b : Int) := Staged
  (move (-l-14) (-l-14) .eye false l.toNat)
  [turn 10 3 .eye adapter,
   move (-17) 9 .X false (a-14).toNat,
   turn (-a-16) (a+3) .X u,
   move (-a-5) (a+15) .swap true 64,
   turn (-a+74) (a+93) .swap d,
   move (-a+67) (a+101) .cw false 64,
   turn (-a-8) (a+175) .cw h,
   move (-a+1) (a+185) .swap false k.toNat,
   turn (-a+k+9) (a+k+198) .swap u,
   move (-a+k+21) (a+k+187) .Y true b.toNat,
   turn (-a+k+b+35) (a+k-b+172) .Y d,
   move (-a+k+b+43) (a+k-b+179) .eye false r.toNat]

theorem oddPath_ok (l r a k b : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (ha : 64 ≤ a) (hk : 64 ≤ k) (hb : 64 ≤ b) :
    Delivers (oddPath l r a k b)
      (port (-l-14) (-l-14) .eye)
      (port (-a+k+b+r+43) (a+k-b+r+179) .eye)
      (l+14+266+a+k+b+r).toNat := by
  unfold oddPath
  close_path

def delay (l r x s z : Int) :=
  if (z-s)%2=0 then evenPath l r ((z-60-s)/2) (x-36) ((z-60+s)/2)
  else
    let a := (z-95-s)/2-64
    oddPath l r a (x-111) (a+68+s)

private theorem retarget {a : Link} {p : Jack} {x y n X Y N : Int}
    (h : Delivers a p (port x y .eye) n.toNat)
    (hx : x=X) (hy : y=Y) (hn : n=N) :
    Delivers a p (port X Y .eye) N.toNat := by
  rw [←hx,←hy,←hn]
  exact h

/-- Both integer delay parities in the actual rule, with arbitrary free
extensions and a common 14-step input margin for the compact adapter. -/
theorem delay_ok (l r x s z : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : 175 ≤ x) (hu : 351+s ≤ z) (hd : 351-s ≤ z) :
    Delivers (delay l r x s z)
      (port (-l-14) (-l-14) .eye)
      (port (x+s+r) (x-s+r) .eye)
      (l+14+x+z+r).toNat := by
  unfold delay
  split
  · have h := evenPath_ok l r ((z-60-s)/2) (x-36) ((z-60+s)/2) hl hr
      (by omega) (by omega) (by omega)
    exact retarget h (by omega) (by omega) (by omega)
  · dsimp only
    have h := oddPath_ok l r ((z-95-s)/2-64) (x-111) ((z-95-s)/2-64+68+s) hl hr
      (by omega) (by omega) (by omega)
    exact retarget h (by omega) (by omega) (by omega)

theorem delay_run (l r x s z : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : 175 ≤ x) (hu : 351+s ≤ z) (hd : 351-s ≤ z)
    (bit : Bool) :
    let t := (l+14+x+z+r).toNat
    let w := delay l r x s z
    run 461 (2*t) (draw (w.idle 0 ++ packet (-l-14,-l-14) .eye bit)) =
      draw (w.idle t ++ packet (x+s+r,x-s+r) .eye bit) :=
  by simpa [port,Jack.showAt,packet] using (delay_ok l r x s z hl hr hx hu hd).whole bit

end CA.Wire
