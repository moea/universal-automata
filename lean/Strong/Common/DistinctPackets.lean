import AnyTick

/-! A count of actual live sites. The seven sites of a packet are distinct,
the lane and the pair index can each be recovered from their coordinates,
and the entire variable list misses the fixed hardware and the new mask. -/
namespace CA.Gate.Node.System
open Assembly
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

private theorem retain {α : Type} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup :=
  List.pairwise_filter.mpr (h.imp fun ne _ _ => ne)

private theorem placed {s : Sites} (h : s.Nodup) (o : Point) (m : Frame) :
    (pose o m s).Nodup := by
  apply List.pairwise_map.mpr
  apply h.imp
  intro a b ne eq
  apply ne
  cases m <;> simp only [Frame.act,Prod.mk.injEq] at eq <;> exact Prod.ext (by omega) (by omega)

private theorem fixed_nodup : fixedSites.Nodup := by
  have line : (Pattern.axis (2^160)).Nodup := by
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

private theorem fixed_x {p : Point} (h : p ∈ fixedSites) : -(2^160) ≤ p.1 := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  simp only
  omega

variable (w : Loader.Word)

private theorem bounds (j : Loader.Index) (i : Nat) (p : Point) (h : p ∈ shotAt w j i) :
    let a := Loader.anchor (translate 1) j
    let d := 16+((w.T+3*i : Nat):Int)*Fabric.Q
    a.1+a.2-1 ≤ p.1+p.2 ∧ p.1+p.2 ≤ a.1+a.2+1 ∧
    a.1-a.2-2*d+1 ≤ p.1-p.2 ∧ p.1-p.2 ≤ a.1-a.2-2*d+7 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have e : ∀ z ∈ H, -1 ≤ z.1-z.2 ∧ z.1-z.2 ≤ 1 ∧ 1 ≤ z.1+z.2 ∧ z.1+z.2 ≤ 7 := by decide
  have := e _ hv
  simp only [alongLine,Frame.act]
  omega

theorem packets_nodup : (packets w).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact placed (s:=H) (by decide) _ _
    · apply (retain List.nodup_range _).imp
      rintro i k ne p hp _ hq rfl
      have h := bounds w j i p hp
      have g := bounds w j k p hq
      unfold Fabric.Q at h g
      omega
  · have lanes : (List.finRange 10).Nodup := by decide
    apply lanes.imp
    rintro j k ne p hp _ hq rfl
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hq
    have h := bounds w j i p hi
    have g := bounds w k l p hl
    simp only [Loader.anchor,Loader.column] at h g
    exact ne (Fin.ext (by omega))

theorem packets_outside (pos : 0 < w.T) (p : Point) (h : p ∈ packets w) :
    p.1 < -(2^160) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hj
  have b := bounds w j i p hi
  simp only [Loader.anchor,Loader.column,Loader.row,translate,position,S,Fabric.Q] at b
  omega

theorem sparse_nodup (pos : 0 < w.T) : (sparseSites w).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨fixed_nodup, packets_nodup w, ?_⟩
  rintro p hp _ hq rfl
  exact Int.not_lt.mpr (fixed_x hp) (packets_outside w pos p hq)

theorem changed_nodup (s : Sites) (h : s.Nodup) : (AnyTick.changed s).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_, retain (placed h _ _) _, ?_⟩
  · decide +kernel
  · rintro p hp _ hq rfl
    exact (of_decide_eq_true (List.mem_filter.mp hq).2) ((AnyTick.tiny 0).1 _ hp)

theorem changed_length (pos : 0 < w.T) :
    (AnyTick.changed (sparseSites w)).length =
      (AnyTick.changed fixedSites).length + (packets w).length := by
  let xs := pose (-observeOrigin.1,-observeOrigin.2) .eye (packets w)
  have keep : (xs.filter fun p => decide (¬ AnyTick.window 0 p.1 p.2)) = xs := by
    apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    apply decide_eq_true
    intro hit
    have inside := hit.1
    have far := packets_outside w pos v hv
    simp only [Close,observeOrigin,Frame.act] at inside
    omega
  unfold xs pose at keep
  simp only [AnyTick.changed,sparseSites,pose,List.map_append,List.filter_append,keep,
    List.length_append,List.length_map,Nat.add_assoc]

end CA.Gate.Node.System

namespace CA.Strong
open Rule54Lean Tag SourceMachine Gate Gate.Node Gate.Node.System
open Loader.Smaller (ones)

variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

/-- In each encoder, every list entry contributes a distinct live site.
The two fixed prefixes have their own lengths. The variable contribution
is the same for both observers. -/
theorem live_count :
    let w := word M z
    let count := 7 * (w.width + 2 + ones w.width w.left + ones w.width w.right)
    (sites M z).Nodup ∧ (sites M z).length = fixedSites.length + count ∧
    (AnyTick.sites M z).Nodup ∧ (AnyTick.sites M z).length =
      (AnyTick.changed fixedSites).length + count := by
  intro w count
  have pos : 0 < w.T := Nat.two_pow_pos _
  have length : (packets w).length = count := (Loader.Smaller.packet_count M z).1
  rw [AnyTick.sites,sites_eq]
  refine ⟨sparse_nodup w pos, ?_, placed (changed_nodup _ (sparse_nodup w pos)) _ _, ?_⟩
  · rw [sparseSites,List.length_append,length]
  · rw [pose,List.length_map,changed_length w pos,length]

#print axioms live_count
end CA.Strong

namespace CA.AnyTick
open Rule54Lean Tag SourceMachine Gate Gate.Node Gate.Node.System
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
variable {N : Nat} (M : Machine (Fin N)) (z : Fin N × Tape)

private def original := pose (-observeOrigin.1,-observeOrigin.2) .eye (Strong.sites M z)
private def removed (p : Point) := decide (window 0 p.1 p.2)

private theorem restrict {xs ys : Sites} (left : xs.Nodup) (right : ys.Nodup)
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

/-- The filter removes exactly the old veto, including all its sites. -/
private theorem replaces :
    ((original M z).filter removed).Perm (gate .veto).rest := by
  let p := program M z
  have local_eq : draw (original M z) = old p.run p.traffic p.train 0 := by
    rw [original,draw_pose,Strong.draw_sites,←starts]; rfl
  have station_eq : (station p.run).startAt 0 = draw (pose observeOrigin .eye (gate .veto).rest) := by
    exact (station p.run).rest_start (by change 256 ≤ (Row.cell 1).d; decide +kernel)
      (Row.valid 1).1 (by change (Row.cell 1).d%2=0; decide +kernel)
  have nodup : (original M z).Nodup := placed (Strong.live_count M z).1 _ _
  refine restrict nodup (by decide +kernel) ?_ ((tiny 0).2)
  intro u inside
  have close : Close 42 (0,0) (u.1,u.2) := by
    have bound := inside.1
    unfold Close at bound ⊢
    omega
  rw [local_eq,local_at _ _ _ _ _ _ close,station_eq,draw_pose]
  simp only [shift,orient,Frame.inv,Frame.act,Int.add_sub_cancel]

/-- The 96-site idle pattern replaces 21 sites in 453 and seven in 461. -/
theorem extra_sites : (sites M z).length =
    (Strong.sites M z).length + (if hostRule = 453 then 75 else 89) := by
  have cut := (replaces M z).length_eq
  have old_size : (gate .veto).rest.length = (if hostRule = 453 then 21 else 7) := by decide
  have new_size : (rest 0).length = 96 := by decide
  have count := List.length_eq_countP_add_countP (l:=original M z) removed
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,cut,old_size] at count
  have length : (original M z).length = (Strong.sites M z).length := by rw [original,pose,List.length_map]
  have keep : (fun p => decide (¬ removed p = true)) =
      (fun p => decide (¬window 0 p.1 p.2)) := by
    funext p
    simp [removed]
  rw [length,keep] at count
  rw [sites,pose,List.length_map,changed,List.length_append,new_size]
  unfold original at count
  split at count <;> split <;> omega

#print axioms extra_sites
end CA.AnyTick
