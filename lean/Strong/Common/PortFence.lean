import PortPins

/-! Clearance in the layout coordinates. Only the permanent line has
unbounded longitudinal extent. Access and crossing segments can meet
their external continuations at the very next physical cut. -/
namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
set_option maxHeartbeats 2000000

/-- At a given time and longitudinal position these are the only
off-line points that could be active, independent of the data bits. -/
def possible (i : Index) (u a : Nat) (x : Int) : Prop :=
  if u < 256 then (-18 ≤ x ∧ x ≤ 20) ∨ (19984 ≤ x ∧ x ≤ 20022)
  else ∃ w ∈ routes i, liveAt a w = true ∧ 2*w.col ≤ x ∧ x ≤ 2*w.col+2

theorem local_possible (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461])
    (q u : Nat) (x y : Int) (h : front d i r q u x y = true) :
    x=y ∨ possible i u (u-128) (x+y-40) := by
  by_cases early : u<256
  · rw [front_film d i r q u early] at h
    have live := Lead.bounds r hr 176 (by decide) (by decide) _ _ (d.ok i)
      q 10000 (by decide) (by decide) (by decide) 128 128 (by decide) (by decide)
      u (by omega) x y h
    unfold Lead.zone at live
    simp only [possible,early,ite_true]
    omega
  rw [front_strip d i r hr q u (by omega)] at h
  change cover (Lead.spent 176 (d.W i) q (u-128) ::
    beams ((routes i).filter (liveAt (u-128))) (d.buses q) (u-128)) x y = true at h
  obtain ⟨p,hp,hit⟩ := (member_cover _ _ _).mp h
  rcases List.mem_cons.mp hp with eq|m
  · subst p
    exact .inl (Lead.line 176 _ _ x y hit)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,time⟩ := List.mem_filter.mp hw
  have validWire := (checks _ _ (checked i)).1 w mem
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true'] at validWire
  have shape := support w (d.buses q) _ validWire.1.1 x y hit
  simp only [possible,early,ite_false]
  exact .inr ⟨w,mem,time,by omega,by omega⟩

theorem footprint (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461])
    (t : Nat) (x y : Int) (lit : Fabric.front (part d i r hr) t x y = true) :
    x-y=2*height i ∨ possible i (phase t) (phase t-128) (x+y) := by
  rw [front_at] at lit
  unfold place Gate.shift at lit
  have b := local_possible d i r hr (epoch t) (phase t) _ _ lit
  rw [show x-(height i-20)+(y-(-height i-20))-40=x+y by omega] at b
  exact b.imp_left (fun h => by omega)

/-- A point outside the bank's fixed strip, or off the memory itself
and clear of each scheduled crossing window within the strip. -/
def Free (i : Index) (u : Nat) (x y : Int) : Prop :=
  x-y < 2*height i-272 ∨ 2*height i+272 < x-y ∨
    ((x-y < 2*height i-4 ∨ 2*height i+4 < x-y) ∧
      (if u < 256 then
        (x+y < -22 ∨ 24 < x+y) ∧ (x+y < 19980 ∨ 20026 < x+y)
      else ∀ w ∈ routes i, liveAt (u-128) w = true →
        x+y < 2*w.col-4 ∨ 2*w.col+6 < x+y))

theorem clear_at (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461])
    {t : Nat} {x y : Int} (lit : Fabric.front (part d i r hr) t x y = true)
    {a b : Int} (free : Free i (phase t) a b) : ¬ Gate.Close 4 (x,y) (a,b) := by
  intro close
  simp only [Gate.Close] at close
  have support := support_bank d i r hr t x y lit
  rcases free with far|far|⟨avoid,check⟩
  · omega
  · omega
  rcases footprint d i r hr t x y lit with on|pos
  · omega
  unfold possible at pos
  split at pos
  · rename_i early
    simp only [early,ite_true] at check
    omega
  · rename_i late
    simp only [late,ite_false] at check
    obtain ⟨w,hw,when,lo,hi⟩ := pos
    have := check _ hw when
    omega

theorem protect (d : Traffic) (i : Index) (r : Nat) (hr : r ∈ [453,461])
    (p : Fabric.Part r)
    (h : ∀ t x y, Fabric.front p t x y = true → Free i (phase t) x y) :
    Fabric.Apart (part d i r hr) p :=
  fun t _ _ lit x y a => clear_at d i r hr lit (h t x y a)

theorem near_access (i : Index) (u : Nat) (x y : Int)
    (off : x-y < 2*height i-4 ∨ 2*height i+4 < x-y)
    (soon : 256 ≤ u ∧ u ≤ 512 ∨ period ≤ u+256) : Free i u x y := by
  refine .inr (.inr ⟨off,?_⟩)
  have lower : 256 ≤ u := by unfold period at *; omega
  simp only [show ¬u<256 by omega,ite_false]
  intro w hw now
  have ok := (checks _ _ (checked i)).1 w hw
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [liveAt,decide_eq_true_eq] at now
  unfold period at soon
  omega

theorem near_cross (i : Index) (u : Nat) (x y : Int)
    (off : x-y < 2*height i-4 ∨ 2*height i+4 < x-y)
    (w : Wire) (hw : w ∈ routes i) (col : 2*w.col ≤ x+y ∧ x+y ≤ 2*w.col+2)
    (time : w.t< u+256 ∧ u < w.t ∨ w.t+256 ≤ u ∧ u < w.t+512) :
    Free i u x y := by
  refine .inr (.inr ⟨off,?_⟩)
  have ok := (checks _ _ (checked i)).1 w hw
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [show ¬u<256 by omega,ite_false]
  intro v hv now
  by_cases eq : v=w
  · subst v
    simp only [liveAt,decide_eq_true_eq] at now
    omega
  have all := (checks _ _ (checked i)).2
  have symm : ∀ {a b : Wire}, Cross.apart a b = true → Cross.apart b a = true := by
    intro a b h
    simp only [Cross.apart,decide_eq_true_eq] at h ⊢
    omega
  let R := fun a b : Wire => a ≠ b → Cross.apart a b = true
  have forward : (routes i).Pairwise R := all.imp (fun {a b} h (_ : a≠b) => h)
  have reverse : (routes i).Pairwise (flip R) := all.imp (fun {a b} h (_ : b≠a) => symm h)
  have distinct : Cross.apart w v = true :=
    List.Pairwise.forall_of_forall_of_flip (fun _ _ h => False.elim (h rfl)) forward reverse hw hv (Ne.symm eq)
  simp only [Cross.apart,decide_eq_true_eq] at distinct
  omega

#print axioms protect
#print axioms near_access
#print axioms near_cross
end CA.Echo.Port.Cross.Layout
