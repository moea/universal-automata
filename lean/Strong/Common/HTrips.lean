import HEntrance
import HCorner
import Timed
/-! Straight, corner and packed-delay trips. Every constructor takes the
physical entry anchor and frame, absolute first launch time and data stream.
"ahead" and "across" are doubled diagonal distances from each port. -/
namespace CA.Fabric
open Gate Wire
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def ahead (a : Jack) (p : Point) := forward a.m p - forward a.m a.p
def across (a : Jack) (p : Point) := lateral a.m p - lateral a.m a.p

def startAt (p : Point) (m : Frame) (lead : Int) : Rigid := ⟨alongLine p m lead,m⟩

def input (p : Point) (m : Frame) : Jack := ⟨p,m,false⟩

theorem socket_east (p : Point) (m : Frame) (l x : Int) :
    (startAt p m l).socket (westPort x) = input (alongLine p m (l+x)) m := by
  cases m <;> simp [startAt,Rigid.socket,Rigid.atPoint,westPort,port,comp,Frame.act,input,alongLine] <;> omega

theorem socket_start (p : Point) (m : Frame) (l : Int) :
    (startAt p m l).socket (westPort (-l)) = input p m := by
  rw [socket_east,show l + -l=0 by omega,along_zero]

theorem ahead_local (p : Point) (m : Frame) (l : Int) (z : Point) :
    ahead (input p m) z = east ((startAt p m l).pull z) + 2*l := by
  cases m <;> simp only [ahead,input,east,startAt,Rigid.pull,forward,alongLine,Frame.inv,Frame.act] <;> omega

theorem across_local (p : Point) (m : Frame) (l : Int) (z : Point) :
    across (input p m) z = north ((startAt p m l).pull z) := by
  cases m <;> simp only [across,input,north,startAt,Rigid.pull,lateral,alongLine,Frame.inv,Frame.act] <;> omega

theorem straight_exit (p : Point) (m : Frame) (l : Int) (z : Point) :
    ahead (input (alongLine p m l) m) z = ahead (input p m) z - 2*l := by
  cases m <;> simp only [ahead,input,forward,alongLine,Frame.inv,Frame.act] <;> omega

def cornerPort (s t : Bool) : Jack :=
  port (if s then 256 else -256) (if s then -256 else 256) (outFrame s t)

def cornerExit (p : Point) (m : Frame) (s t : Bool) :=
  (startAt p m 256).socket (cornerPort s t)

theorem corner_eval (p : Point) (m : Frame) (s t : Bool) :
    cornerExit p m s t =
      input ((alongLine p m 256).1 + (m.act (if s then 256 else -256)
        (if s then -256 else 256)).1,
        (alongLine p m 256).2 + (m.act (if s then 256 else -256)
        (if s then -256 else 256)).2) (comp m (outFrame s t)) := rfl

theorem corner_exit (p : Point) (m : Frame) (s t : Bool) (z : Point) :
    ahead (cornerExit p m s t) z = (if s then across (input p m) z else -across (input p m) z) - 512 := by
  cases s <;> cases t <;> cases m <;>
    simp [ahead,across,input,forward,lateral,cornerExit,cornerPort,port,startAt,Rigid.socket,
      Rigid.atPoint,Frame.inv,Frame.act,comp,outFrame,alongLine] <;> omega

theorem straight_ok (p : Point) (m : Frame) (n : Nat) :
    Delivers (ray (input p m) n) (input p m) (input (alongLine p m n) m) n :=
  ⟨ray_works _ _,stage_enclosed (.free (input p m) n) trivial,rfl,rfl,rfl⟩

def straight (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (n : Nat) (pos : 0 < n) (short : n < Q) : Trip :=
  ⟨_,_,_,n,straight_ok p m n,pos,short,g,bs⟩

def cornerTime (s t : Bool) := (512+Wire.extra s t).toNat

theorem corner_ok (p : Point) (m : Frame) (s t : Bool) :
    Delivers ((startAt p m 256).place (elbow s t 0 0))
      (input p m) (cornerExit p m s t) (cornerTime s t) := by
  have h := (elbow_ok s t 0 0 (by decide) (by decide)).move (startAt p m 256)
  rw [←socket_start p m 256]
  simpa only [cornerTime,cornerExit,cornerPort,westPort,Int.zero_add,Int.add_zero,
    Int.neg_zero,Int.zero_sub] using h

def cornerTrip (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool) (s t : Bool) : Trip :=
  ⟨_,_,_,_,corner_ok p m s t,by cases s <;> cases t <;> decide,
    by cases s <;> cases t <;> decide,g,bs⟩

def packedSpan : Int := span + 64
def packedTime (D : Int) := (packedSpan+D).toNat

structure Affordable (D : Int) : Prop where
  lo : 511 + 316*(Trunk.count:Int) ≤ D
  hi : 5*D ≤ 4*(Q:Int)

theorem Affordable.cap {D : Int} (h : Affordable D) : D ≤ 2*(Trunk.period:Int) := by
  have e : Trunk.period=Q := by decide
  have := h.hi
  omega

theorem Affordable.length {D : Int} (h : Affordable D) : 0 < packedTime D ∧ packedTime D < Q := by
  rcases h with ⟨a,b⟩
  unfold packedTime packedSpan span Trunk.count Q at *
  omega

theorem packed_ok (p : Point) (m : Frame) (D : Int) (h : Affordable D) :
    Delivers ((startAt p m 64).place (guarded D))
      (input p m) (input (alongLine p m packedSpan) m) (packedTime D) := by
  have v := (guarded_ok D h.lo h.cap).delivery.move (startAt p m 64)
  rw [socket_start,socket_east,show (64:Int)+span=packedSpan by unfold packedSpan; omega] at v
  exact v

def packedTrip (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (D : Int) (h : Affordable D) : Trip :=
  ⟨_,_,_,_,packed_ok p m D h,h.length.1,h.length.2,g,bs⟩

end CA.Fabric
