import ShortSamples

/-! The three pairs of opposite bits force three departures from ether.
On a flight the last two departures must be on a single packet, while
the first one is at a stationary slot. -/
namespace Detector.Unrestricted.Short
open Rule54 Rule54Lean Manifest Program

/-- Equal residues see equal bits on ether. A disagreement already
forces a non-ether digit in one of the two backward cones. -/
private theorem departure {x : BRow} {s : Nat} {i j : Int}
    (small : s < 4) (le : i ≤ j) (eq : i%4 = j%4)
    (first : steps s (ungroup x) i = true) (second : steps s (ungroup x) j = false) :
    ∃ z, i-6 ≤ 4*z ∧ 4*z ≤ j+3 ∧ x z ≠ 13 := by
  apply Classical.byContradiction
  intro absent
  have ether (z : Int) (l : i-6 ≤ 4*z) (u : 4*z ≤ j+3) : x z = 13 :=
    Classical.byContradiction (fun ne => absent ⟨_,l,u,ne⟩)
  have same : steps s (ungroup x) i = steps s (ungroup x) j := by
    apply cone
    intro d a b
    unfold ungroup
    rw [ether _ (by omega) (by omega),ether _ (by omega) (by omega),
        show (i+d)%4 = (j+d)%4 by omega]
  rw [first,second] at same
  contradiction

private theorem front_lead {x : BRow} {s : Nat} {X : Int}
    (small : s < 4) (hit : Hit (steps s (ungroup x)) X) :
    (∃ i, X-6 ≤ 4*i ∧ 4*i ≤ X+15 ∧ x i ≠ 13) ∧
    (∃ j, X+4*gap-10 ≤ 4*j ∧ 4*j ≤ X+4*gap+3 ∧ x j ≠ 13) := by
  obtain ⟨i,l,u,h⟩ := departure small (by omega) (by omega) hit.front.1 hit.front.2.1
  obtain ⟨j,l',u',h'⟩ := departure small (by omega) (by omega) hit.train.1 hit.train.2.1
  exact ⟨⟨i,l,by omega,h⟩,⟨j,by omega,u',h'⟩⟩

theorem no_collision {x : BRow} {s n : Nat} {X : Int}
    (small : s < 4) (bg : quiet x 40010) (nt : n ≤ 131072)
    (hit : Hit (steps s (ungroup (ticks n x))) X) : False := by
  obtain ⟨⟨i,il,iu,f⟩,⟨j,jl,ju,g⟩⟩ := front_lead small hit
  simp only [gap] at jl ju
  exact apart (collision_near bg nt f) (collision_near bg nt g)
    (by omega) (by unfold Layout.P; omega)

private theorem near_or_packet {x : BRow} {a i : Int} {w : Word}
    (bg : quiet x 4096) (h : fly x a w i ≠ 13) :
    Near 4096 i ∨ (a ≤ i ∧ i < a+w.length) := by
  unfold fly at h
  split at h
  · right; assumption
  · exact .inl (near_of_quiet (by decide) bg h)

/-- Sharp bounds on the displacement from the start of the packet.
The two endpoint witnesses are over 9989 grouped digits apart. -/
theorem flight {x : BRow} {a X : Int} {s : Nat} {w : Word}
    (small : s < 4) (bg : quiet x 4096) (len : w.length ≤ 9997)
    (hit : Hit (steps s (ungroup (fly x a w))) X) :
    9989 < w.length ∧ -3 ≤ X+4*gap-4*a ∧ X+4*gap-4*a ≤ 13 ∧
    ∃ k : Int, 4*origin k - 16400 ≤ X ∧ X ≤ 4*origin k + 16400 := by
  obtain ⟨⟨i,il,iu,f⟩,⟨j,jl,ju,g⟩⟩ := front_lead small hit
  obtain ⟨z,zl,zu,h⟩ := departure small (by omega) (by omega) hit.train.2.2.1 hit.train.2.2.2
  simp only [gap] at jl ju zl zu ⊢
  have st : Near 4096 i := by
    rcases near_or_packet bg f with near|moving
    · exact near
    rcases near_or_packet bg g with lead|moving'
    · rcases near_or_packet bg h with tail|moving''
      · exact (apart lead tail (by omega) (by unfold Layout.P; omega)).elim
      · omega
    · omega
  have lead := (near_or_packet bg g).resolve_left
    (fun hn => apart st hn (by omega) (by unfold Layout.P; omega))
  have tail := (near_or_packet bg h).resolve_left
    (fun hn => apart st hn (by omega) (by unfold Layout.P; omega))
  obtain ⟨k,l,u⟩ := st
  exact ⟨by omega,by omega,by omega,k,by omega,by omega⟩


/-- Translate a cone from grouped coordinates to an isolated word. -/
private theorem transport {x : BRow} {w : Word} {s : Nat} {X a : Int}
    (small : s < 4)
    (agree : ∀ i, X-6 ≤ 4*i → 4*i ≤ X+3 → x i = Track.solo 0 w (i-a)) :
    steps s (ungroup (Track.solo 0 w)) (X-4*a) = steps s (ungroup x) X := by
  apply cone
  intro d lo hi
  unfold ungroup
  rw [agree _ (by omega) (by omega),
      show (X-4*a+d)/4 = (X+d)/4-a by omega,show (X-4*a+d)%4 = (X+d)%4 by omega]

/-- The train probes see only the isolated packet, including its ether
padding. All contributing grouped sites are in the quiet gap. -/
theorem isolate_train {x : BRow} {a X k : Int} {s : Nat} {w : Word}
    (small : s < 4) (bg : quiet x 4096)
    (nearL : 4*origin k - 16400 ≤ X) (nearU : X ≤ 4*origin k + 16400)
    (hit : ends (steps s (ungroup (fly x a w))) (X+4*gap)) :
    ends (steps s (ungroup (Track.solo 0 w))) (X+4*gap-4*a) := by
  have step (i : Int) (l : X+4*gap-4 ≤ i) (u : i ≤ X+4*gap+39985) :
      steps s (ungroup (Track.solo 0 w)) (i-4*a) =
      steps s (ungroup (fly x a w)) i := by
    apply transport small
    intro j lo hi
    have ether : x j = 13 := by
      apply bg k <;> simp only [gap,origin,Layout.P] at * <;> omega
    simp only [fly,ether,Track.solo,paint,Int.sub_zero,Int.zero_add]
    split <;> rename_i h
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]
  unfold ends
  rw [show X+4*gap-4*a-4 = X+4*gap-4-4*a by omega,
      show X+4*gap-4*a+39984-7 = X+4*gap+39984-7-4*a by omega,
      show X+4*gap-4*a+39984+1 = X+4*gap+39984+1-4*a by omega,
      step _ (by omega) (by omega),step _ (by omega) (by omega),
      step _ (by omega) (by omega),step _ (by omega) (by omega)]
  exact hit

/-- The station probes see only the stationary word. A disagreement at
two equal residues also puts a finite bound on the local translation. -/
theorem isolate_station {a X k : Int} {s : Nat} {w : Word} {slots : Int → Word}
    (small : s < 4) (grid : Grid.Parked slots)
    (nearL : 4*origin k - 16400 ≤ X) (nearU : X ≤ 4*origin k + 16400)
    (r : X+4*gap-4*a ≤ 13)
    (hit : station (steps s (ungroup (fly (Grid.row slots) a w))) X) :
    -46 ≤ X-4*origin k ∧ X-4*origin k ≤ 4*((slots k).length:Int)+3 ∧
    station (steps s (ungroup (Track.solo 0 (slots k)))) (X-4*origin k) := by
  have step (i : Int) (l : X ≤ i) (u : i ≤ X+43) :
      steps s (ungroup (Track.solo 0 (slots k))) (i-4*origin k) =
      steps s (ungroup (fly (Grid.row slots) a w)) i := by
    apply transport small
    intro j lo hi
    rw [fly,if_neg (by unfold gap at r; omega)]
    rw [Grid.near_site slots grid k _ (by simp only [Grid.origin,Grid.P,Layout.P,origin] at *; omega)
      (by simp only [Grid.origin,Grid.P,Layout.P,origin] at *; omega)]
    simp only [Track.solo,paint,Grid.origin,Grid.P,origin,Int.sub_zero,Int.zero_add]
    split <;> rename_i h
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]
  have localHit : station (steps s (ungroup (Track.solo 0 (slots k)))) (X-4*origin k) := by
    unfold station
    rw [show X-4*origin k+12 = X+12-4*origin k by omega,
        show X-4*origin k+43 = X+43-4*origin k by omega,
        step _ (by omega) (by omega),step _ (by omega) (by omega),
        step _ (by omega) (by omega)]
    exact hit
  obtain ⟨j,l,u,h⟩ := departure small (by omega) (by omega) localHit.1 localHit.2.1
  have finite := Track.solo_nonether _ _ _ h
  exact ⟨by omega,by omega,localHit⟩

end Detector.Unrestricted.Short
