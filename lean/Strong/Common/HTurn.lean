import Host
import HDelay
namespace CA.Wire
open Gate
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def elbow (s t : Bool) (l r : Int) : Link :=
  match s,t with
  | true,true => Staged
      (move (-l-256) (-l-256) .eye false (l+245).toNat)
      [turn (-1) 0 .eye h,
       move 9 (-9) .Y false (r+247).toNat]
  | true,false => Staged
      (move (-l-256) (-l-256) .eye false (l+333).toNat)
      [turn 87 88 .eye h,
       move 97 79 .Y false 64,
       turn 174 7 .Y u,
       move 163 (-5) .anti true 64,
       turn 84 (-83) .anti d,
       move 91 (-91) .ccw false (r+165).toNat]
  | false,true => Staged
      (move (-l-256) (-l-256) .eye false (l+163).toNat)
      [turn (-80) (-85) .eye u,
       move (-91) (-73) .cw true 64,
       turn (-170) 5 .cw d,
       move (-163) 13 .swap false 64,
       turn (-88) 87 .swap h,
       move (-97) 97 .cw false (r+159).toNat]
  | false,false => Staged
      (move (-l-256) (-l-256) .eye false (l+251).toNat)
      [turn 8 3 .eye u,
       move (-3) 15 .cw true 64,
       turn (-82) 93 .cw d,
       move (-75) 101 .swap false 64,
       turn 0 175 .swap h,
       move (-9) 185 .cw false 64,
       turn (-81) 262 .cw u,
       move (-93) 251 .half true 64,
       turn (-171) 172 .half d,
       move (-179) 179 .X false (r+77).toNat]

def outFrame : Bool → Bool → Frame
  | true,true => .Y
  | true,false => .ccw
  | false,true => .cw
  | false,false => .X

def extra : Bool → Bool → Int
  | true,true => 2
  | true,false => 184
  | false,true => 8
  | false,false => 190

theorem elbow_ok (s t : Bool) (l r : Int) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    Delivers (elbow s t l r)
      (port (-l-256) (-l-256) .eye)
      (port (if s then r+256 else -r-256) (if s then -r-256 else r+256) (outFrame s t))
      (l+512+extra s t+r).toNat := by
  cases s <;> cases t <;> simp only [elbow,extra,outFrame,Bool.false_eq_true,ite_false,ite_true]
  all_goals close_path

theorem elbow_run (s t : Bool) (l r : Int) (hl : 0 ≤ l) (hr : 0 ≤ r) (bit : Bool) :
    let n := (l+512+extra s t+r).toNat
    let w := elbow s t l r
    let q := (if s then r+256 else -r-256,if s then -r-256 else r+256)
    run hostRule (2*n) (draw (w.idle 0 ++ packet (-l-256,-l-256) .eye bit)) =
      draw (w.idle n ++ packet q (outFrame s t) bit) := by
  have h := (elbow_ok s t l r hl hr).whole bit
  simpa [port,Jack.showAt,packet] using h

end CA.Wire
