import HPlan
import GateAdapter
/-! Unbounded two-delay and odd-adjusted physical paths. -/
namespace CA.Wire
open Gate Stage
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

/-- The half-turned VETO absorbs the side H of a fork. The central
ray advances by 38 along the incoming direction and 7 transversely
in 48 diagonal steps. Hence this adapter reverses the time parity. -/
def adapter : Box := ⟨⟨(0,0),.eye,false⟩,⟨(45,31),.eye,false⟩,
  (20,20),48,adapterRest453,adapter453Alt⟩

theorem checkAdapter : Checked adapter :=
  box_checked adapter (by decide) (by decide) adapter453Phase adapterIdle453
    (wideAdapter453 true) (wideAdapter453Local false) (wideAdapter453Local true) (by decide +kernel)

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
  (move (-l-14) (-l-14) .eye false (l+14).toNat)
  [turn 0 0 .eye adapter,
   move 45 31 .eye false 64,
   turn 122 103 .eye u,
   move 111 115 .cw true a.toNat,
   turn (-a+96) (a+129) .cw d,
   move (-a+103) (a+137) .swap false k.toNat,
   turn (-a+k+111) (a+k+150) .swap u,
   move (-a+k+123) (a+k+139) .Y true b.toNat,
   turn (-a+k+b+137) (a+k-b+124) .Y d,
   move (-a+k+b+145) (a+k-b+131) .eye false r.toNat]

theorem oddPath_ok (l r a k b : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (ha : 64 ≤ a) (hk : 139 ≤ k) (hb : 64 ≤ b) :
    Delivers (oddPath l r a k b)
      (port (-l-14) (-l-14) .eye)
      (port (-a+k+b+r+145) (a+k-b+r+131) .eye)
      (l+14+208+a+k+b+r).toNat := by
  unfold oddPath
  close_path

def delay (l r x s z : Int) :=
  if (z-s)%2=0 then evenPath l r ((z-60-s)/2) (x-36) ((z-60+s)/2)
  else oddPath l r ((z-63-s)/2) (x-138) ((z-77+s)/2)

private theorem retarget {a : Link} {p : Jack} {x y n X Y N : Int}
    (h : Delivers a p (port x y .eye) n.toNat)
    (hx : x=X) (hy : y=Y) (hn : n=N) :
    Delivers a p (port X Y .eye) N.toNat := by
  rw [←hx,←hy,←hn]
  exact h

/-- Both integer delay parities in the actual rule, with arbitrary free
extensions and a common 14-step input margin for the compact adapter. -/
theorem delay_ok (l r x s z : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : 277 ≤ x) (hu : 351+s ≤ z) (hd : 351-s ≤ z) :
    Delivers (delay l r x s z)
      (port (-l-14) (-l-14) .eye)
      (port (x+s+r) (x-s+r) .eye)
      (l+14+x+z+r).toNat := by
  unfold delay
  split
  · have h := evenPath_ok l r ((z-60-s)/2) (x-36) ((z-60+s)/2) hl hr
      (by omega) (by omega) (by omega)
    exact retarget h (by omega) (by omega) (by omega)
  · have h := oddPath_ok l r ((z-63-s)/2) (x-138) ((z-77+s)/2) hl hr
      (by omega) (by omega) (by omega)
    exact retarget h (by omega) (by omega) (by omega)

theorem delay_run (l r x s z : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : 277 ≤ x) (hu : 351+s ≤ z) (hd : 351-s ≤ z)
    (bit : Bool) :
    let t := (l+14+x+z+r).toNat
    let w := delay l r x s z
    run 453 (2*t) (draw (w.idle 0 ++ packet (-l-14,-l-14) .eye bit)) =
      draw (w.idle t ++ packet (x+s+r,x-s+r) .eye bit) :=
  by simpa [port,Jack.showAt,packet] using (delay_ok l r x s z hl hr hx hu hd).whole bit

end CA.Wire
