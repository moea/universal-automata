import ZoneObserve
import ZonePacketCount

/-! The sparse lists count actual live sites. The variable loader misses
    the fixed square, and a 13-site terminal replaces one
    reference veto. Neither change depends on the input bits. -/
namespace CA.ZoneLine.Planar
open Gate Gate.Node Gate.Node.System AnyTick
open Rule54Lean Tag SourceMachine
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

theorem sites_nodup : (sites M z).Nodup := by
  rw [sites,List.nodup_append]
  refine ⟨collect_nodup _ _, ZoneLoader.packets_unique _ _, ?_⟩
  rintro p hp _ hq rfl
  have := collect_x hp
  have := ZoneLoader.outside_square _ Start.translation _ _ hq
  omega

private def original := pose (-observeOrigin.1,-observeOrigin.2) .eye (sites M z)

/-- The filter removes exactly the old veto, including all its sites. -/
private theorem replaces :
    ((original M z).filter removed).Perm (gate .veto).rest := by
  have local_eq : draw (original M z) = old (row M z) (memory M z) (word M z).train 0 := by
    rw [original,draw_pose,draw_sites,←starts]; rfl
  have station_eq : (station (row M z)).startAt 0 = draw (pose observeOrigin .eye (gate .veto).rest) := by
    exact (station (row M z)).rest_start (by change 256 ≤ (Row.cell 1).d; decide +kernel)
      (Row.valid 1).1 (by change (Row.cell 1).d%2=0; decide +kernel)
  have nodup : (original M z).Nodup := placed (sites_nodup M z) _ _
  refine restrict nodup (by decide +kernel) ?_ ((tiny 0).2)
  intro u inside
  have close : Close 42 (0,0) (u.1,u.2) := by
    have bound := inside.1
    unfold Close at bound ⊢
    omega
  rw [local_eq,local_at _ _ _ _ _ _ close,station_eq,draw_pose]
  simp only [shift,orient,Frame.inv,Frame.act,Int.add_sub_cancel]

/-- The 13-site idle pattern replaces 21 sites in 453 and seven in 461. -/
theorem extra_sites : (anySites M z).length =
    (sites M z).length - (if hostRule = 453 then 21 else 7) + 13 := by
  exact replacement_size _ (replaces M z)

/-- Both starts use the enable packet, two park packets and the same word.
    The terminal changes only the fixed part of the list. -/
theorem count :
    let xs := (Stream15.input M z).row
    let cells := 7*(3 + xs.length + xs.countP Prod.fst + xs.countP Prod.snd)
    (sites M z).Nodup ∧ (sites M z).length = fixedSites.length + cells ∧
    (anySites M z).Nodup ∧ (anySites M z).length =
      fixedSites.length + cells - (if hostRule = 453 then 21 else 7) + 13 := by
  intro xs cells
  have n := sites_nodup M z
  have e : (sites M z).length = fixedSites.length + cells := by
    rw [sites,List.length_append]
    exact congrArg (fixedSites.length + ·) (ZoneLoader.packet_count _ (word M z)).1
  exact ⟨n,e,placed (changed_nodup _ n) _ _,by rw [extra_sites,e]⟩

/-- The support bound is quadratic in the number of initial tape pairs: the
enable pulse is sent from a distance of `2^(J0 a0) - 2` slots. -/
theorem radius_bound : ZoneLoader.radius (word M z) ≤
    2^160 + 2^177*(2^37+2^21*(((Stream15.input M z).row.length+2)*((Stream15.input M z).row.length+2))) := by
  obtain ⟨_,_,_,h⟩ := first_zone (Stream15.input M z).row.length
  change 2^(4*zone M z+1) ≤ _ at h
  change 2^160+2*2^(4*zone M z+1)*Fabric.Q ≤ _
  unfold Fabric.Q
  omega

/-- The combined origin translations have taxicab length 204 on both hosts. -/
theorem any_exterior (x y : Int) (far : ZoneLoader.radius (word M z) + 204 < dist x y) :
    draw (anySites M z) x y = false := by
  rw [any_correct,anyCell,shift,patch]
  have base : 2^160 ≤ ZoneLoader.radius (word M z) := Nat.le_add_right _ _
  split
  · rename_i inside
    have near := inside.1
    simp only [Close,aim] at near
    unfold dist at far
    split at near <;> omega
  rw [localView,shift]
  apply exterior
  unfold dist at far ⊢
  simp [aim,observeOrigin]
  omega

theorem any_radius_bound (x y : Int)
    (far : 2^160 + 2^177*(2^37+2^21*(((Stream15.input M z).row.length+2)*
      ((Stream15.input M z).row.length+2))) + 204 < dist x y) :
    draw (anySites M z) x y = false :=
  any_exterior M z x y (Nat.lt_of_le_of_lt (Nat.add_le_add_right (radius_bound M z) 204) far)

#print axioms radius_bound
#print axioms any_radius_bound
#print axioms extra_sites
#print axioms count
end CA.ZoneLine.Planar
