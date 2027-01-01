import Terminal

/-! No flight shows the word. A word that moves west can stand close to a
station in front of it, so that case is passed on to the collision that
follows. All other positions are excluded here. -/
namespace Detector.Terminal
open Rule54 Rule54Lean Manifest
open Rule54Lean.Track (solo)

/-- The moving word keeps two digits of background behind it and one
digit in front of it. -/
def Apart (s : Int → Word) (a : Int) (w : Word) : Prop :=
  ∀ k, s k = [] ∨ origin k+((s k).length:Int) ≤ a-2 ∨ a+(w.length:Int)+1 < origin k

section
variable {s : Int → Word} {a : Int} {w : Word} {X : Int} {n : Nat}

private theorem slot (g : Grid.Parked s) (X : Int) : ∃ k, ∀ d, X-16 ≤ 4*d → 4*d ≤ X+292 →
    Grid.row s d = solo (origin k) (s k) d := by
  refine ⟨((X+292)/4)/Layout.P,fun d l u => ?_⟩
  apply Grid.near_site s g <;> simp only [Grid.origin,Grid.P,Layout.P] <;> omega

private theorem blank (v : Word) (o d : Int) (h : v = [] ∨ d < o ∨ o+(v.length:Int) ≤ d) :
    solo o v d = 13 := by
  apply Classical.byContradiction
  intro ne
  have := Track.solo_nonether _ _ _ ne
  rcases h with rfl | h | h
  · simp at this; omega
  · omega
  · omega

private theorem covered {x : BRow} {d : Int} (h : a ≤ d ∧ d < a+w.length) :
    fly x a w d = w[(d-a).toNat]?.getD 13 := by rw [fly,if_pos h]

private theorem open_ {x : BRow} {d : Int} (h : ¬(a ≤ d ∧ d < a+w.length)) :
    fly x a w d = x d := by rw [fly,if_neg h]

/-- Where both background digits are empty, a flight is a translation. -/
private theorem carried {x : BRow} {d e : Int} (h : x d = 13) (h' : x (d+e) = 13) :
    fly x (a-e) w d = fly x a w (d+e) := by
  unfold fly
  by_cases c : a-e ≤ d ∧ d < a-e+w.length
  · rw [if_pos c,if_pos (by omega)]; congr 3; omega
  · rw [if_neg c,if_neg (by omega),h,h']

theorem flight_west (g : Grid.Parked s) (pos : Apart s a w) (small : n < 4)
    (next : tick (fly (Grid.row s) a w) = fly (Grid.row s) (a-1) w)
    (h : Begins (steps n (ungroup (fly (Grid.row s) a w))) X) :
    ∃ k, s k ≠ [] ∧ origin k+((s k).length:Int) ≤ a-2 ∧
      (∀ c, origin k+((s k).length:Int) ≤ c → c ≤ a-2 → 143 ≤ 4*c-X ∧ 4*c-X ≤ 151) ∧
      ∀ d, X-16 ≤ 4*d → 4*d ≤ X+292 → Grid.row s d = solo (origin k) (s k) d := by
  obtain ⟨k,near⟩ := slot g X
  have vacant (d : Int) (l : X-16 ≤ 4*d) (u : 4*d ≤ X+292)
      (e : s k = [] ∨ d < origin k ∨ origin k+((s k).length:Int) ≤ d) : Grid.row s d = 13 := by
    rw [near d l u]; exact blank _ _ _ e
  rcases pos k with e | e | e
  · refine (moving small h fun d l u => ?_).elim
    rw [next]
    exact carried (vacant _ (by omega) (by omega) (.inl e)) (vacant _ (by omega) (by omega) (.inl e))
  · by_cases ne : s k = []
    · refine (moving small h fun d l u => ?_).elim
      rw [next]
      exact carried (vacant _ (by omega) (by omega) (.inl ne)) (vacant _ (by omega) (by omega) (.inl ne))
    refine ⟨k,ne,e,fun c l u => rest_west small h ⟨fun d dl du dc => ?_,fun d dl du dc => ?_⟩,near⟩
    · rw [next,Int.add_zero,open_ (by omega),open_ (by omega)]
    · rw [next]
      exact carried (vacant _ (by omega) (by omega) (.inr (.inr (by omega))))
        (vacant _ (by omega) (by omega) (.inr (.inr (by omega))))
  · refine (west_rest (c:=a+w.length) small h ⟨fun d dl du dc => ?_,fun d dl du dc => ?_⟩).elim
    · rw [next]
      exact carried (vacant _ (by omega) (by omega) (.inr (.inl (by omega))))
        (vacant _ (by omega) (by omega) (.inr (.inl (by omega))))
    · rw [next,Int.add_zero,open_ (by omega),open_ (by omega)]

theorem flight_east (g : Grid.Parked s) (pos : Apart s a w) (small : n < 4)
    (next : tick (fly (Grid.row s) a w) = fly (Grid.row s) (a+1) w)
    (h : Begins (steps n (ungroup (fly (Grid.row s) a w))) X) : False := by
  obtain ⟨k,near⟩ := slot g X
  have vacant (d : Int) (l : X-16 ≤ 4*d) (u : 4*d ≤ X+292)
      (e : s k = [] ∨ d < origin k ∨ origin k+((s k).length:Int) ≤ d) : Grid.row s d = 13 := by
    rw [near d l u]; exact blank _ _ _ e
  have back (d : Int) (x : Grid.row s d = 13) (y : Grid.row s (d+-1) = 13) :
      fly (Grid.row s) (a+1) w d = fly (Grid.row s) a w (d+-1) := by
    have := carried (a:=a) (w:=w) x y
    rwa [show a - -1 = a+1 by omega] at this
  rcases pos k with e | e | e
  · refine rest_east (c:=(X-100)/4) small h ⟨fun d l _ u => by omega,fun d l u _ => ?_⟩
    rw [next]
    exact back _ (vacant _ (by omega) (by omega) (.inl e)) (vacant _ (by omega) (by omega) (.inl e))
  · refine rest_east (c:=a-1) small h ⟨fun d dl du dc => ?_,fun d dl du dc => ?_⟩
    · rw [next,Int.add_zero,open_ (by omega),open_ (by omega)]
    · rw [next]
      exact back _ (vacant _ (by omega) (by omega) (.inr (.inr (by omega))))
        (vacant _ (by omega) (by omega) (.inr (.inr (by omega))))
  · refine east_rest (c:=a+w.length+1) small h ⟨fun d dl du dc => ?_,fun d dl du dc => ?_⟩
    · rw [next]
      exact back _ (vacant _ (by omega) (by omega) (.inr (.inl (by omega))))
        (vacant _ (by omega) (by omega) (.inr (.inl (by omega))))
    · rw [next,Int.add_zero,open_ (by omega),open_ (by omega)]
end
end Detector.Terminal
