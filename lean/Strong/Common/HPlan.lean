import Host
import HCover
namespace CA.Wire
open Gate Stage
set_option maxHeartbeats 2000000

def port (x y : Int) (m : Frame) (long := false) : Jack := ⟨(x,y),m,long⟩
def turn (x y : Int) (m : Frame) (a : Box) := gate ((Rigid.mk (x,y) m).box a)
def move (x y : Int) (m : Frame) (long : Bool) (k : Nat) :=
  free (port x y m long) k

theorem turn_ready (x y : Int) (m : Frame) (a : Box) (h : Checked a) :
    Ready (turn x y m a) := place_checked _ _ h

def last (a : Stage) : List Stage → Jack
  | [] => a.exit
  | b::w => last b w

def time (a : Stage) : List Stage → Nat
  | [] => a.wire.duration
  | b::w => a.wire.duration + time b w

theorem last_eq (a : Stage) (w : List Stage) :
    (Staged a w).target = (last a w).showAt 0 := by
  induction w generalizing a with
  | nil => cases a <;> rfl
  | cons b w ih => exact ih b

theorem time_eq (a : Stage) (w : List Stage) :
    (Staged a w).duration = time a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => exact congrArg (fun n => a.wire.duration+n) (ih b)

structure Delivers (a : Link) (p q : Jack) (n : Nat) : Prop where
  checked : Works a
  enclosed : Enclosed a
  start : a.source = p.showAt 0
  stop : a.target = q.showAt 0
  clock : a.duration = n

theorem Delivers.whole {a : Link} {p q : Jack} {n : Nat}
    (v : Delivers a p q n) (b : Bool) :
    run hostRule (2*n) (draw (a.idle 0 ++ onBit b (p.showAt 0))) =
      draw (a.idle n ++ onBit b (q.showAt 0)) := by
  rw [←v.start,←v.stop,←v.clock]
  exact serial_run v.checked b

theorem validated (a : Stage) (w : List Stage) (p q : Jack) (n : Nat)
    (h : ∀ b ∈ a::w, Ready b) (c : Linked a w) (d : (a::w).Pairwise Safe)
    (i : a.entry=p) (o : last a w=q) (t : time a w=n) :
    Delivers (Staged a w) p q n :=
  ⟨stages_works a w h c d,staged_enclosed a w h c d,by rw [staged_source,i],by rw [last_eq,o],by rw [time_eq,t]⟩

/-- Directly inspect just stage lengths, without unfolding the hardware pictures. -/
@[simp] theorem move_time (x y : Int) (m : Frame) (l : Bool) (n : Nat) :
    (move x y m l n).wire.duration = n := rfl
@[simp] theorem turn_time (x y : Int) (m : Frame) (a : Box) :
    (turn x y m a).wire.duration = a.len := rfl

end CA.Wire
