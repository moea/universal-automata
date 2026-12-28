import HCross

/-! Finite incoming H streams. Each slot records a bit and the number of
diagonal steps until the following slot. Coordinates are physical. -/
namespace CA.Gate
set_option maxHeartbeats 1200000

def alongLine (p : Point) (m : Frame) (d : Int) : Point :=
  (p.1+(m.act d d).1, p.2+(m.act d d).2)

@[simp] theorem along_zero (p : Point) (m : Frame) : alongLine p m 0 = p := by
  cases m <;> simp [alongLine,Frame.act]

theorem along_add (p : Point) (m : Frame) (i j : Int) :
    alongLine (alongLine p m i) m j = alongLine p m (i+j) := by
  cases m <;> simp [alongLine,Frame.act] <;> omega

theorem as_move (p : Point) (m : Frame) (k : Nat) :
    fly p m k = alongLine p m k := rfl

abbrev Slots := List (Bool × Nat)

def Wide (w : Slots) : Prop := ∀ z ∈ w, 20 ≤ z.2

def spanTime : Slots → Nat
  | [] => 0
  | (_,g)::w => g + spanTime w

def incoming (p : Point) (m : Frame) : Slots → Sites
  | [] => []
  | (b,g)::w => packet p m b ++ incoming (alongLine p m (-(g:Int))) m w

theorem packet_x (p : Point) (m : Frame) (b : Bool) (a : Point)
    (ha : a ∈ packet p m b) : p.1-4 ≤ a.1 ∧ a.1 ≤ p.1+4 := by
  have bnd : ∀ z ∈ H, -4 ≤ (m.act z.1 z.2).1 ∧ (m.act z.1 z.2).1 ≤ 4 := by
    cases m <;> decide +kernel
  cases b
  · simp [packet,onBit] at ha
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have := bnd z hz
    dsimp only
    omega

theorem incoming_member (p : Point) (m : Frame) (w : Slots) (a : Point)
    (ha : a ∈ incoming p m w) :
    ∃ k : Int, 0 ≤ k ∧ ∃ b, a ∈ packet (alongLine p m (-k)) m b := by
  induction w generalizing p with
  | nil => simp [incoming] at ha
  | cons z w ih =>
    obtain ⟨b,g⟩ := z
    rw [incoming,List.mem_append] at ha
    rcases ha with hp|hs
    · exact ⟨0,by decide,b,by simpa using hp⟩
    · obtain ⟨k,hk,c,hc⟩ := ih _ hs
      rw [along_add] at hc
      exact ⟨(g:Int)+k,by omega,c,by rwa [show -((g:Int)+k)= -(g:Int) + -k by omega]⟩

theorem incoming_sep (p : Point) (m : Frame) (b : Bool) (g : Nat) (hg : 20 ≤ g)
    (w : Slots) :
    Separate (packet p m b) (incoming (alongLine p m (-(g:Int))) m w) := by
  intro a ha z hz hc
  obtain ⟨k,hk,c,hc'⟩ := incoming_member _ _ _ _ hz
  rw [along_add] at hc'
  have one := packet_x _ _ _ _ ha
  have two := packet_x _ _ _ _ hc'
  unfold Close at hc
  cases m <;> simp only [alongLine,Frame.act] at two <;> omega

theorem packet_step (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (b : Bool) : run r 2 (draw (packet p m b)) =
      draw (packet (alongLine p m 1) m b) := by
  cases b
  · funext x y
    exact blank2 r hr x y
  · exact flight r hr p m H (Or.inl rfl) 1

theorem incoming_step (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (w : Slots) (hw : Wide w) : run r 2 (draw (incoming p m w)) =
      draw (incoming (alongLine p m 1) m w) := by
  induction w generalizing p with
  | nil =>
    funext x y
    exact blank2 r hr x y
  | cons z w ih =>
    obtain ⟨b,g⟩ := z
    have hg : 20 ≤ g := hw (b,g) (by simp)
    have htail : Wide w := fun a ha => hw a (by simp [ha])
    funext x y
    rw [incoming,incoming,superpose2 r hr _ _ (incoming_sep p m b g hg w),
      packet_step r hr,ih _ htail,along_add,along_add,
      show -(g:Int)+1=1+ -(g:Int) by omega]
    simp [draw]

theorem incoming_flight (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (w : Slots) (hw : Wide w) (T : Nat) :
    run r (2*T) (draw (incoming p m w)) = draw (incoming (fly p m T) m w) := by
  induction T with
  | zero => rw [as_move]; simp [run,iter]
  | succ T ih =>
    rw [Nat.mul_succ,show run r (2*T+2) (draw (incoming p m w)) =
       run r 2 (run r (2*T) (draw (incoming p m w))) from iter_add _ _ _ _,
       ih,incoming_step _ hr _ _ _ hw,as_move,as_move,along_add]
    simp

theorem incoming_append (p : Point) (m : Frame) (u v : Slots) :
    incoming p m (u++v) = incoming p m u ++
      incoming (alongLine p m (-((spanTime u):Int))) m v := by
  induction u generalizing p with
  | nil => simp [spanTime,incoming]
  | cons z w ih =>
    obtain ⟨b,g⟩ := z
    simp only [List.cons_append,incoming,ih,spanTime,List.append_assoc,along_add]
    rw [show -(g:Int)+ -((spanTime w):Int) = -((g + spanTime w : Nat):Int) by omega]

theorem incoming_cut (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (u v : Slots) (hw : Wide (u++v)) :
    run r (2*spanTime u) (draw (incoming p m (u++v))) =
      draw (incoming (fly p m (spanTime u)) m u ++ incoming p m v) := by
  rw [incoming_flight _ hr _ _ _ hw,incoming_append,as_move,along_add,
    show (spanTime u:Int) + -((spanTime u):Int) = 0 by omega,along_zero]

def tag (g : Nat) (bs : List Bool) : Slots := bs.map fun b => (b,g)
def train (p : Point) (m : Frame) (g : Nat) (bs : List Bool) : Sites :=
  incoming p m (tag g bs)

theorem wide_tag {g : Nat} (hg : 20 ≤ g) (bs : List Bool) : Wide (tag g bs) := by
  intro z hz
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
  exact hg

theorem tag_span (g : Nat) (bs : List Bool) : spanTime (tag g bs) = bs.length * g := by
  induction bs with
  | nil => simp [tag,spanTime]
  | cons b w ih =>
    change g + spanTime (tag g w) = (w.length+1)*g
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem train_flight (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (bs : List Bool) (T : Nat) :
    run r (2*T) (draw (train p m g bs)) = draw (train (fly p m T) m g bs) :=
  incoming_flight r hr p m _ (wide_tag hg bs) T

theorem train_cut (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (u v : List Bool) :
    run r (2*(u.length*g)) (draw (train p m g (u++v))) =
      draw (train (fly p m (u.length*g)) m g u ++ train p m g v) := by
  have h : tag g (u++v) = tag g u ++ tag g v := List.map_append
  have hw := wide_tag hg (u++v)
  rw [h] at hw
  unfold train
  rw [h,← tag_span]
  exact incoming_cut r hr p m _ _ hw

theorem train_pop (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (b : Bool) (v : List Bool) :
    run r (2*g) (draw (train p m g (b::v))) =
      draw (packet (fly p m g) m b ++ train p m g v) := by
  simpa [train,tag,incoming] using train_cut r hr p m g hg [b] v
end CA.Gate
