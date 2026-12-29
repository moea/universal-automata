import RunBeacon
import FinitePattern
import Rule54Lean.U15Universal

/-! Facts used unchanged by both controllers. Each terminal proof supplies
only its own trajectory and the local comparison with the reference veto. -/
namespace CA.AnyTick
open Gate Gate.Node Gate.Node.System Rule54Lean.Tag
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

theorem stop_unique {X : Type} {f : X → Option X} {x : X} {i j : Nat}
    (a : StopsIn f i x) (b : StopsIn f j x) : i=j := by
  induction a generalizing j with
  | stop h =>
    cases b with
    | stop => rfl
    | more e _ => simp [h] at e
  | more h _ ih =>
    cases b with
    | stop e => simp [h] at e
    | more e rest =>
      rw [h] at e
      cases e
      exact congrArg Nat.succ (ih rest)

def changed (s : Sites) : Sites :=
  let localSites := pose (-observeOrigin.1,-observeOrigin.2) .eye s
  rest 0 ++ localSites.filter fun p => decide (¬ window 0 p.1 p.2)

theorem changed_eq (s : Sites) :
    draw (changed s) = patch 0 (localView (draw s)) := by
  let selected := pose (-observeOrigin.1,-observeOrigin.2) .eye s
  have e : localView (draw s) = draw selected := by rw [draw_pose]; rfl
  funext x y
  rw [e,patch]
  change draw (rest 0 ++ selected.filter (fun p => decide (¬window 0 p.1 p.2))) x y = _
  split
  · rename_i inside
    simp [draw,idle,inside]
  · rename_i outside
    have none : (x,y) ∉ rest 0 := fun h => outside ((tiny 0).1 _ h)
    simp [draw,none,outside]

theorem retain {α : Type} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup :=
  List.pairwise_filter.mpr (h.imp fun ne _ _ => ne)

theorem placed {s : Sites} (h : s.Nodup) (o : Point) (m : Frame) :
    (pose o m s).Nodup := by
  apply List.pairwise_map.mpr
  apply h.imp
  intro a b ne eq
  apply ne
  cases m <;> simp only [Frame.act,Prod.mk.injEq] at eq <;> exact Prod.ext (by omega) (by omega)

theorem collect_nodup (r : Nat) (a : Scene) : (Pattern.collect r a).Nodup := by
  have line : (Pattern.axis r).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp
    intro i j ne eq
    omega
  apply retain
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.pairwise_map.mpr (line.imp fun h eq => h (congrArg Prod.snd eq))
  · apply line.imp
    intro x y ne a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact fun eq => ne (congrArg Prod.fst eq)

theorem collect_x {r : Nat} {a : Scene} {p : Point} (h : p ∈ Pattern.collect r a) : -(r:Int) ≤ p.1 := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  simp only
  omega

theorem changed_nodup (s : Sites) (h : s.Nodup) : (AnyTick.changed s).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_, retain (placed h _ _) _, ?_⟩
  · decide +kernel
  · rintro p hp _ hq rfl
    exact (of_decide_eq_true (List.mem_filter.mp hq).2) ((AnyTick.tiny 0).1 _ hp)

def removed (p : Point) := decide (window 0 p.1 p.2)

theorem restrict {xs ys : Sites} (left : xs.Nodup) (right : ys.Nodup)
    (same : ∀ u : Point, window 0 u.1 u.2 → draw xs u.1 u.2 = draw ys u.1 u.2)
    (small : ∀ u ∈ ys, window 0 u.1 u.2) :
    (xs.filter removed).Perm ys := by
  apply List.perm_iff_count.mpr
  intro u
  rw [(retain left removed).count,right.count]
  by_cases inside : window 0 u.1 u.2
  · have eq : u ∈ xs ↔ u ∈ ys := decide_eq_decide.mp (same u inside)
    simp [removed,inside,eq]
  · have absent : u ∉ ys := fun h => inside (small _ h)
    simp [removed,inside,absent]

/-- Removing a translated veto of the right shape changes only the
fixed part of the site count. The final translation preserves it. -/
theorem replacement_size (s : Sites)
    (cut : ((pose (-observeOrigin.1,-observeOrigin.2) .eye s).filter removed).Perm
      (gate .veto).rest) :
    (pose (-aim.1,-aim.2) .eye (changed s)).length =
      s.length - (if hostRule = 453 then 21 else 7) + 13 := by
  let original := pose (-observeOrigin.1,-observeOrigin.2) .eye s
  have eq := cut.length_eq
  have old_size : (gate .veto).rest.length = (if hostRule = 453 then 21 else 7) := by decide
  have new_size : (rest 0).length = 13 := by decide
  have count := List.length_eq_countP_add_countP (l:=original) removed
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,eq,old_size] at count
  have length : original.length = s.length := by simp only [original,pose,List.length_map]
  have keep : (fun p => decide (¬ removed p = true)) =
      (fun p => decide (¬window 0 p.1 p.2)) := by
    funext p
    simp [removed]
  rw [length,keep] at count
  rw [pose,List.length_map,changed,List.length_append,new_size]
  unfold original at count
  split at count <;> split <;> omega

end CA.AnyTick
