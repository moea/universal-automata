import GateSlots

namespace CA.Gate

def Socket.direction (s : Socket) (back : Bool) : RayDir :=
  match s.m with
  | .eye | .swap => if back then .nw else .se
  | .ccw | .Y => if back then .sw else .ne
  | .cw | .X => if back then .ne else .sw
  | .half | .anti => if back then .se else .nw

def signed (back : Bool) (d : Nat) : Int := if back then -(d:Int) else d
def Socket.ray (s : Socket) (back : Bool) (d : Nat) : Arm :=
  ⟨s.direction back,s.atTime (signed back d)⟩

theorem Socket.ray_eq (s : Socket) (back : Bool) (d k : Nat) :
    (s.ray back d).atStep k = s.atTime (signed back (d+k)) := by
  simp only [ray,Arm.atStep,atTime,pose,List.map_map]
  apply List.map_congr_left
  intro p _
  cases h : s.m <;> cases back <;>
    simp [direction,h,RayDir.step,alongLine,Frame.act,signed] <;> omega

theorem socket_step (r : Nat) (hr : r ∈ [453,461]) (s : Socket) (ok : s.valid)
    (k : Int) : run r 2 (draw (s.atTime k)) = draw (s.atTime (k+1)) := by
  unfold Socket.valid at ok
  unfold Socket.atTime
  rw [←along_add]
  rcases ok with e|e
  · rw [e]
    funext x y
    exact blank2 r hr x y
  · exact flight r hr _ _ _ e 1

theorem sep_reverse {a b : Sites} (h : Separate a b) : Separate b a := by
  intro x hx y hy hxy
  apply h _ hy _ hx
  unfold Close at *
  omega

theorem stages (r : Nat) (hr : r ∈ [453,461]) (p : Pins)
    (ok : p.1.valid ∧ p.2.valid) (s t : Sites) (h : run r 2 (draw s) = draw t)
    (k : Int) (a : Separate (p.1.atTime k) s) (b : Separate (p.2.atTime k) s)
    (ab : Separate (p.1.atTime k) (p.2.atTime k)) :
    run r 2 (draw (stage s p k)) = draw (stage t p (k+1)) := by
  have z : Separate (s ++ p.1.atTime k) (p.2.atTime k) := by
    intro u hu
    exact (List.mem_append.mp hu).elim (sep_reverse b u) (ab u)
  funext x y
  rw [stage,superpose2 r hr _ _ z,superpose2 r hr _ _ (sep_reverse a),h,
      socket_step r hr p.1 ok.1, socket_step r hr p.2 ok.2]
  simp [stage,draw,Bool.or_assoc]

def safePins (g : Plan) (p : Pins) (back : Bool) (d : Nat) : Prop :=
    p.1.valid ∧ p.2.valid ∧
    ready (g.rest ++ g.alt) (p.1.ray back d) (p.2.ray back d) = true
instance (g : Plan) (p : Pins) (back : Bool) (d : Nat) :
    Decidable (safePins g p back d) := by unfold safePins; infer_instance

theorem far_stage (g : Plan) (hr : g.r ∈ [453,461]) (p : Pins)
    (back : Bool) (d : Nat) (ok : safePins g p back d)
    (k : Nat) (hk : d ≤ k) (i j : Nat)
    (phase : run g.r 2 (draw (g.idle i)) = draw (g.idle j)) :
    run g.r 2 (draw (stage (g.idle i) p (signed back k))) =
      draw (stage (g.idle j) p (signed back k + 1)) := by
  have h := safe_rays _ _ _ ok.2.2 (k-d) (k-d)
  rw [Socket.ray_eq,Socket.ray_eq,Nat.add_sub_of_le hk] at h
  have imp (x : Point) (hx : x ∈ g.idle i) : x ∈ g.rest ++ g.alt := by
    simp only [Plan.idle] at hx
    split at hx <;> simp [hx]
  exact stages _ hr p ⟨ok.1,ok.2.1⟩ _ _ phase _
    (fun x hx y hy => h.1 x hx y (imp y hy))
    (fun x hx y hy => h.2.1 x hx y (imp y hy)) h.2.2

theorem idle_step (g : Plan) (first : run g.r 2 (draw g.rest) = draw g.alt)
    (second : run g.r 4 (draw g.rest) = draw g.rest)
    (i j : Nat) (h : i%2 ≠ j%2) :
    run g.r 2 (draw (g.idle i)) = draw (g.idle j) := by
  by_cases u : i%2=0
  · simp [Plan.idle,u,show j%2≠0 by omega,first]
  · simp [Plan.idle,u,show j%2=0 by omega]
    rw [←first]
    exact (iter_add _ 2 2 _).symm.trans second

def construct (g : Plan) (pad : Nat)
    (hr : g.r ∈ [453,461]) (pos : 0 < g.len) (even : g.len%2=0)
    (first : run g.r 2 (draw g.rest) = draw g.alt)
    (second : run g.r 4 (draw g.rest) = draw g.rest)
    (nearIn : ∀ a b (k : Fin pad),
      check g.r 2 g.center (g.inSites a b (k.val+1)) (g.inSites a b k.val) = true)
    (nearOut : ∀ a b (k : Fin pad),
      check g.r 2 g.center (g.outSites a b k.val) (g.outSites a b (k.val+1)) = true)
    (farIn : ∀ a b, safePins g (g.inputs a b) true pad)
    (farOut : ∀ a b, safePins g (g.outputs a b) false pad)
    (active : ∀ a b, run g.r (2*g.len) (g.atIn a b 0) = g.atOut a b 0)
    (narrow : ∀ a b, Localized g.r (2*g.len) g.center (g.inSites a b 0)) :
    Device where
  toPlan := g
  host := hr
  positive := pos
  even := even
  enter := by
    intro a b d
    by_cases h : d < pad
    · exact checked _ _ _ _ _ hr (nearIn a b ⟨d,h⟩)
    · have e := far_stage g hr _ _ _ (farIn a b) (d+1) (by omega) (d+1) d
        (idle_step g first second _ _ (by omega))
      simp only [signed,ite_true,show -((d+1:Nat):Int)+1=-(d:Int) by omega] at e
      exact e
  leave := by
    intro a b d
    by_cases h : d < pad
    · exact checked _ _ _ _ _ hr (nearOut a b ⟨d,h⟩)
    · have e := far_stage g hr _ _ _ (farOut a b) d (by omega) d (d+1)
        (idle_step g first second _ _ (by omega))
      exact e
  active := active
  narrow := narrow
end CA.Gate
