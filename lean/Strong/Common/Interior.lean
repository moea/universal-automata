import GateWorld

/-! The same certificate that protects the terminal at its original
    observation point isolates a complete 42-step diamond around its centre. -/

namespace CA.AnyTick
open Gate Gate.Assembly Gate.Node Gate.Node.System Fabric Fabric.Path
open Echo.Port.Cross.Layout (Traffic translated_bound moved height)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def near (x y : Int) := Close 42 observeOrigin (x,y)

theorem wire (a : Anchor) (bits : Nat → Bool) (c : Code)
    (h : c.ok=true) (ok : Guard.codePass a c = true)
    (t : Nat) (x y : Int) (here : near x y) :
    front (make a bits c h).part t x y = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have inside := Guard.within _ _ _ h t (x,y) hit
  have ok' := (Bool.and_eq_true _ _ |>.mp ok).2
  have cond := Guard.allowed_near (Guard.region a c) a.g c 1 ok'
  simp only [Guard.Box.has] at inside
  simp only [Guard.Box.near,Guard.column,Guard.pitchX,show (1:Row.Index).val=1 from rfl] at cond
  simp only [near,Close,observeOrigin] at here
  exact (cond (by omega)).1 (by omega)

theorem compiled (a : Anchor) (bits : Nat → Bool) (r : Nat)
    (cs : List Code) (h : admissible r cs = true) (ok : Guard.loop a cs = true)
    (v : Trip) (hv : v ∈ compile a bits r cs h) (t : Nat) (x y : Int) (here : near x y) :
    front v.part t x y = false := by
  induction cs generalizing a r with
  | nil => simp [compile] at hv
  | cons c cs ih =>
    simp only [Guard.loop,Bool.and_eq_true] at ok
    rw [compile,List.mem_cons] at hv
    rcases hv with rfl|tail
    · exact wire _ _ _ _ ok.1 _ _ _ here
    · exact ih _ _ _ ok.2 tail

theorem external_off (w : Fin 10 → Loader.Train) (d : Traffic) (s : Node.Streams)
    (p : Part hostRule) (h : p ∈ loaded w ++ banks d ++ paths s)
    (t : Nat) (x y : Int) (here : near x y) :
    front p t x y = false := by
  simp only [List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨j,rfl⟩ := loaded_mem w p h
    apply Bool.eq_false_iff.mpr
    intro hit
    have l := Guard.upper j (w j) t x y hit
    unfold Guard.firstY Loader.row at l
    rw [Guard.translation] at l
    simp only [near,Close,observeOrigin] at here
    omega
  · obtain ⟨i,rfl⟩ := banks_mem d p h
    apply Bool.eq_false_iff.mpr
    intro hit
    have e := translated_bound _ _ _ _ _ _ _ _ hit
    change Guard.delta+2*height i-268 ≤ x-y ∧ x-y ≤ Guard.delta+2*height i+268 at e
    rw [Guard.translation] at e
    unfold height at e
    simp only [near,Close,observeOrigin] at here
    omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨a,ha⟩,_,inside⟩ := List.mem_flatMap.mp hv
    exact compiled a.start (s a.id) _ a.code _ (Guard.drawing _ ha) v inside t x y here

theorem other_off (a : Row.Run) (i : Row.Index) (diff : i ≠ 1)
    (t : Nat) (x y : Int) (here : near x y) :
    front (Row.part a i) t x y = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  rw [Row.scene] at hit
  have one := ((Row.cell i).station a.s).bound _ _ _ hit
  have mid := Guard.center a i
  have h : i.val ≠ 1 := fun e => diff (Fin.ext e)
  simp only [Guard.column,Guard.pitchX] at mid
  simp only [near,Close,observeOrigin] at here one
  omega

def station (a : Row.Run) := (Row.cell 1).station a.s

theorem terminal_only (a : Row.Run) (d : Traffic) (w : Fin 10 → Loader.Train)
    (t : Nat) (x y : Int) (here : near x y) :
    layer (fabric a d w) t x y = (station a).startAt t x y := by
  apply Bool.eq_iff_iff.mpr
  unfold station
  rw [←Row.scene]
  rw [layer,components]
  change (∃ p ∈ Row.bank a :: (loaded w ++ banks d ++ paths a.s), _) ↔ _
  constructor
  · rintro ⟨p,h,e⟩
    rcases List.mem_cons.mp h with rfl|hp
    · obtain ⟨i,hi⟩ := (Row.standard.pixels a _ _ _).mp e
      by_cases isOne : i=1
      · subst i
        exact hi
      rw [other_off a i isOne t _ _ here] at hi
      exact (Bool.false_ne_true hi).elim
    rw [external_off w d a.s p hp t x y here] at e
    exact (Bool.false_ne_true e).elim
  · exact fun h => ⟨_,List.mem_cons_self,(Row.standard.pixels a _ _ _).mpr ⟨1,h⟩⟩

#print axioms terminal_only
end CA.AnyTick
