import Host
import HSafe
/-! A geometric support formula for each instant of a physical path.
The fixed part consists of radius-48 diamonds around device centers.
The moving part contributes radius 11 only during the appropriate free leg. -/
namespace CA.Wire
open Gate Gate.Assembly

def Link.region (a : Link) (i : Int) (p : Point) := a.fixed p ∨ a.moving i p

structure Enclosed (a : Link) : Prop where
  quiet : ∀ p, Dormant a p → a.fixed p
  active : ∀ k ≤ a.duration, ∀ p : Point, a.active k p.1 p.2 = true → a.region k p

theorem stage_enclosed (a : Stage) (h : Ready a) : Enclosed a.wire := by
  cases a with
  | gate b =>
    change Checked b at h
    exact ⟨h.quiet,fun k hk p hp => .inl (h.active p ⟨k,hk,hp⟩)⟩
  | free j n =>
    refine ⟨fun _ hp => False.elim (ray_sleep hp),?_⟩
    intro k hk p hp
    change k ≤ n at hk
    change (ray j n).active k _ _ = true at hp
    rw [ray_run] at hp
    exact .inr ⟨by omega,by omega,ray_bound _ _ _ (of_decide_eq_true hp)⟩

theorem chain_enclosed {a b : Link} (ha : Works a) (hb : Works b) (d : Independent a b)
    (e : a.target = b.source) (ca : Enclosed a) (cb : Enclosed b) :
    Enclosed (chain a b) := by
  constructor
  · intro p h
    exact (chain_idle h).imp (ca.quiet _) (cb.quiet _)
  · intro k hk p hp
    change k ≤ a.duration+b.duration at hk
    change (a.fixed p ∨ b.fixed p) ∨ a.moving k p ∨ b.moving ((k:Int)-a.duration) p
    by_cases i : k ≤ a.duration
    · rw [chain_first hb d k i] at hp
      rcases (Bool.or_eq_true _ _).mp hp with g|g
      · exact (ca.active _ i p g).elim (fun z => .inl (.inl z)) (fun z => .inr (.inl z))
      · exact .inl (.inr (cb.quiet p ⟨_,g⟩))
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a.duration ≤ k by omega)
      rw [chain_second ha hb d e n (by omega)] at hp
      rw [show ((a.duration+n:Nat):Int)-a.duration=n by omega]
      rcases (Bool.or_eq_true _ _).mp hp with g|g
      · exact .inl (.inl (ca.quiet p ⟨_,g⟩))
      · exact (cb.active n (by omega) p g).elim (fun z => .inl (.inr z)) (fun z => .inr (.inr z))

theorem serial_enclosed (a : Link) (w : List Link) (hw : ∀ b ∈ a::w, Works b)
    (hm : Matched a w) (hp : (a::w).Pairwise Independent)
    (hz : ∀ b ∈ a::w, Enclosed b) : Enclosed (series a w) := by
  induction w generalizing a with
  | nil => exact hz a (by simp)
  | cons b w ih =>
    obtain ⟨ab,hrest⟩ := List.pairwise_cons.mp hp
    obtain ⟨e,hm⟩ := hm
    have hs : ∀ y ∈ b::w, Works y := fun y hy => hw _ (by simp [hy])
    obtain ⟨hb,fc⟩ := series_works b w hs hm hrest
    have meet : a.target = (series b w).source := by rw [series_source,e]
    exact chain_enclosed (hw _ (by simp)) hb (fc _ ab) meet (hz _ (by simp))
      (ih b hs hm hrest (fun y hy => hz _ (by simp [hy])))

theorem staged_enclosed (a : Stage) (w : List Stage)
    (h : ∀ b ∈ a::w, Ready b) (c : Linked a w) (d : (a::w).Pairwise Safe) :
    Enclosed (Staged a w) := by
  apply serial_enclosed _ _ _ (wired a w c) _
  · intro l hl
    change l ∈ (a::w).map Stage.wire at hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact stage_enclosed _ (h _ hb)
  · intro l hl
    change l ∈ (a::w).map Stage.wire at hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact stage_works _ (h _ hb)
  · change ((a::w).map Stage.wire).Pairwise Independent
    rw [List.pairwise_map]
    exact d.imp_of_mem (fun {x y} hx hy g => stage_ind _ _ (h x hx) (h y hy) g)

theorem quiet_run {a : Link} (h : Works a) (n : Nat) :
    run hostRule (2*n) (a.quiet 0) = a.quiet n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show run hostRule (2*n+2) (a.quiet 0) =
      run hostRule 2 (run hostRule (2*n) (a.quiet 0)) from iter_add _ _ _ _,ih,h.resting]
    simp

def Link.initial (a : Link) (b : Bool) := draw (a.idle 0 ++ onBit b a.source)

theorem Enclosed.even {a : Link} (z : Enclosed a) (h : Works a) (b : Bool)
    (k : Nat) (hk : k ≤ a.duration) (p : Point)
    (hp : run hostRule (2*k) (a.initial b) p.1 p.2 = true) : a.region k p := by
  cases b
  · simp only [Link.initial,onBit,Bool.false_eq_true,ite_false,List.append_nil] at hp
    change run hostRule (2*k) (a.quiet 0) _ _ = true at hp
    rw [quiet_run h] at hp
    exact .inl (z.quiet _ ⟨_,hp⟩)
  · exact z.active k hk p hp

theorem Enclosed.all_ticks {a : Link} (z : Enclosed a) (h : Works a) (b : Bool)
    (k : Nat) (hk : k ≤ 2*a.duration) (p : Point)
    (hp : run hostRule k (a.initial b) p.1 p.2 ≠ decide (k%2=1)) :
    ∃ q, Close (k%2:Nat) p q ∧ a.region (k/2:Nat) q := by
  by_cases par : k%2=0
  · refine ⟨p,by unfold Close; omega,z.even h b _ (by omega) p ?_⟩
    rw [show 2*(k/2)=k by omega]
    simpa [par] using hp
  · have K : k = 2*(k/2)+1 := by omega
    let f := run hostRule (2*(k/2)) (a.initial b)
    by_cases hit : ∃ q : Point, Close 1 p q ∧ f q.1 q.2 = true
    · obtain ⟨q,near,g⟩ := hit
      exact ⟨q,by rwa [show ((k%2:Nat):Int)=1 by omega],z.even h b _ (by omega) q g⟩
    · exfalso
      apply hp
      rw [decide_eq_true (by omega),K]
      rw [show run hostRule (2*(k/2)+1) (a.initial b) = run hostRule 1 f from iter_add _ _ _ _]
      change (Rule.ofNat hostRule).ca.step f p.1 p.2 = true
      rw [light1 hostRule f empty _ _ (by
        intro i j ij
        cases e : f i j
        · rfl
        · exact False.elim (hit ⟨(i,j),ij,e⟩))]
      simp only [Rule.step_eq,empty]; decide

end CA.Wire
