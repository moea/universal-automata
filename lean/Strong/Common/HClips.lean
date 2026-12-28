import HTrips
namespace CA.Fabric
open Gate Wire
set_option maxHeartbeats 2000000

structure Clipped (a : Trip) : Prop where
  fixed : ∀ z, a.l.fixed z → 16 ≤ ahead a.src z ∧ ahead a.dst z ≤ -16
  moving : ∀ z, uses a z → -11 ≤ ahead a.src z ∧ ahead a.dst z ≤ 11

/-- Closed bounds relative to the input anchor and its two signed axes. -/
structure Bounds (a : Trip) (l r b t : Int) : Prop where
  in_box : ∀ z, a.l.fixed z ∨ uses a z →
    l ≤ ahead a.src z ∧ ahead a.src z ≤ r ∧ b ≤ across a.src z ∧ across a.src z ≤ t

theorem Bounds.front {a : Trip} {l r b t : Int} (h : Bounds a l r b t) (i : Nat)
    (z : Point) (k : front a.part i z.1 z.2 = true) :
    l ≤ ahead a.src z ∧ ahead a.src z ≤ r ∧ b ≤ across a.src z ∧ across a.src z ≤ t := by
  apply h.in_box
  rcases a.bounds i z k with g|⟨e,u⟩
  · exact .inl g
  · exact .inr ⟨_,e,u⟩

theorem straight_bounds (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (n : Nat) (pos : 0 < n) (short : n < Q) :
    Bounds (straight p m g bs n pos short) (-11) (2*n+11) (-11) 11 := by
  constructor
  intro z hz
  rcases hz with k|⟨i,_,h⟩
  · exact False.elim k
  change 0 ≤ (i:Int) ∧ (i:Int) ≤ n ∧ Close 11 (alongLine p m i) z at h
  change -11 ≤ ahead (input p m) z ∧ ahead (input p m) z ≤ _ ∧
    -11 ≤ across (input p m) z ∧ across (input p m) z ≤ 11
  cases m <;> simp only [Close,alongLine,Frame.act,Frame.inv,ahead,across,
    input,forward,lateral] at h ⊢ <;> omega

theorem straight_clip (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (n : Nat) (pos : 0 < n) (short : n < Q) :
    Clipped (straight p m g bs n pos short) := by
  refine ⟨fun _ h => False.elim h,?_⟩
  intro z hz
  have b := (straight_bounds p m g bs n pos short).in_box z (.inr hz)
  change -11 ≤ ahead (input p m) z ∧ ahead (input (alongLine p m n) m) z ≤ 11
  rw [straight_exit]
  have t : ahead (input p m) z ≤ 2*n+11 := b.2.1
  exact ⟨b.1,by omega⟩

def side (s : Bool) (p : Jack) (z : Point) := if s then across p z else -across p z

theorem side_local (p : Point) (m : Frame) (s : Bool) (z : Point) :
    side s (input p m) z =
       (if s then north else south) ((startAt p m 256).pull z) := by
  rw [side,across_local p m 256]
  cases s <;> simp [north,south] <;> omega

theorem corner_fixed (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (s t : Bool) (z : Point) (h : (cornerTrip p m g bs s t).l.fixed z) :
    edgeMin s t + 512 ≤ ahead (input p m) z ∧
    ahead (input p m) z ≤ (if t then 26 else 224) + 512 ∧
    -48 ≤ side s (input p m) z ∧ side s (input p m) z ≤ edgeMax s t := by
  let q := (startAt p m 256).pull z
  have a := (corner_bounds s t).1.fixed q h
  have b := (corner_bounds s t).2.fixed q h
  rw [ahead_local p m 256,side_local]
  exact ⟨by unfold q at a; omega,by unfold q at a; omega,b⟩

theorem corner_moving (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (s t : Bool) (z : Point) (h : uses (cornerTrip p m g bs s t) z) :
    -11 ≤ ahead (input p m) z ∧
    ahead (input p m) z ≤ (if t then 11 else 187) + 512 ∧
    -11 ≤ side s (input p m) z ∧ side s (input p m) z ≤ 523 := by
  obtain ⟨i,_,h⟩ := h
  let q := (startAt p m 256).pull z
  have a := (corner_bounds s t).1.moving i q h
  have b := (corner_bounds s t).2.moving i q h
  rw [ahead_local p m 256,side_local]
  exact ⟨by unfold q at a; omega,by unfold q at a; omega,b⟩

theorem corner_clip (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (s t : Bool) : Clipped (cornerTrip p m g bs s t) := by
  constructor
  · intro z h
    have b := corner_fixed _ _ _ _ _ _ _ h
    change 16 ≤ ahead (input p m) z ∧ ahead (cornerExit p m s t) z ≤ -16
    rw [corner_exit]
    unfold side at b
    cases s <;> cases t <;> simp only [edgeMin,edgeMax] at b <;> omega
  · intro z h
    have b := corner_moving _ _ _ _ _ _ _ h
    change -11 ≤ ahead (input p m) z ∧ ahead (cornerExit p m s t) z ≤ 11
    rw [corner_exit]
    unfold side at b
    omega

theorem corner_box (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (s t : Bool) :
    Bounds (cornerTrip p m g bs s t) (-11) (if t then 538 else 736)
      (if s then -48 else -523) (if s then 523 else 48) := by
  constructor
  intro z hz
  change -11 ≤ ahead (input p m) z ∧ ahead (input p m) z ≤ _ ∧
    _ ≤ across (input p m) z ∧ across (input p m) z ≤ _
  rcases hz with h|h
  · have b := corner_fixed _ _ _ _ _ _ _ h
    cases s <;> cases t <;> simp only [edgeMin,edgeMax,side,Bool.false_eq_true,ite_true,ite_false] at b ⊢ <;> omega
  · have b := corner_moving _ _ _ _ _ _ _ h
    cases s <;> cases t <;> simp only [side,Bool.false_eq_true,ite_true,ite_false] at b ⊢ <;> omega

theorem packed_clip (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (D : Int) (h : Affordable D) : Clipped (packedTrip p m g bs D h) := by
  have v := guarded_ok D h.lo h.cap
  constructor
  · intro z hz
    have a := v.start.fixed ((startAt p m 64).pull z) hz
    have b := v.stop.fixed ((startAt p m 64).pull z) hz
    change 16 ≤ ahead (input p m) z ∧ ahead (input (alongLine p m packedSpan) m) z ≤ -16
    rw [straight_exit,ahead_local p m 64]
    unfold west at a
    unfold east at b
    unfold east packedSpan
    omega
  · rintro z ⟨i,_,hz⟩
    have a := v.start.moving i ((startAt p m 64).pull z) hz
    have b := v.stop.moving i ((startAt p m 64).pull z) hz
    change -11 ≤ ahead (input p m) z ∧ ahead (input (alongLine p m packedSpan) m) z ≤ 11
    rw [straight_exit,ahead_local p m 64]
    unfold west at a
    unfold east at b
    unfold east packedSpan
    omega

theorem packed_box (p : Point) (m : Frame) (g : Nat) (bs : Nat → Bool)
    (D : Int) (h : Affordable D) :
    Bounds (packedTrip p m g bs D h) (-11) (2*packedSpan+11) (-(4*(Trunk.count:Int)+127)) 127 := by
  constructor
  intro z hz
  obtain ⟨i,hz⟩ : ∃ i : Int, (guarded D).region i ((startAt p m 64).pull z) := by
    rcases hz with u|⟨i,_,u⟩
    · exact ⟨0,.inl u⟩
    · exact ⟨i,.inr u⟩
  have v := (guarded_ok D h.lo h.cap).inside i _ hz
  change -11 ≤ ahead (input p m) z ∧ ahead (input p m) z ≤ _ ∧
    _ ≤ across (input p m) z ∧ across (input p m) z ≤ _
  rw [ahead_local p m 64,across_local p m 64]
  unfold Rectangle at v
  unfold east north packedSpan
  omega


theorem ahead_close (a : Jack) (p q : Point) (h : Close 4 p q) :
    ahead a q ≤ ahead a p + 4 := by
  have := close_frame a.m p q h
  unfold ahead
  omega

/-- A shared cut is safe without a crossing analysis when the two
consecutive occupancies together fit in one period. -/
theorem Clipped.handoff {a b : Trip} (ha : Clipped a) (hb : Clipped b)
    (join : a.dst=b.src) (time : a.g+a.n=b.g) (short : a.n+b.n ≤ Q) :
    Apart a.part b.part := by
  intro t x y u i j v near
  have c := ahead_close a.dst (x,y) (i,j) near
  rw [join] at c
  rcases a.bounds t (x,y) u with s|⟨s,k⟩
  · have l := (ha.fixed _ s).2
    rw [join] at l
    rcases b.bounds t (i,j) v with h|⟨h,q⟩
    · have r := (hb.fixed _ h).1
      omega
    · have r := (hb.moving (i,j) ⟨_,h,q⟩).1
      omega
  · have l := (ha.moving (x,y) ⟨_,s,k⟩).2
    rw [join] at l
    rcases b.bounds t (i,j) v with h|⟨h,_⟩
    · have r := (hb.fixed _ h).1
      omega
    · unfold age elapsed Q at s h
      unfold Q at short
      omega

#print axioms straight_clip
#print axioms corner_box
#print axioms corner_clip
#print axioms packed_box
#print axioms packed_clip
#print axioms Clipped.handoff
end CA.Fabric
