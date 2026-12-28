import Host
import GateAssembly
import HTrain
/-! Sequential composition of physical wires in the selected host.
All times in this module count pairs of ticks. The signed quiet phase allows
any initial alignment, including a passage starting in the middle of a chain. -/
namespace CA.Wire
open Gate Gate.Assembly

structure Link where
  source : Sites
  target : Sites
  duration : Nat
  idle : Int → Sites
  fixed : Point → Prop
  moving : Int → Point → Prop

def Link.quiet (a : Link) (t : Int) := draw (a.idle t)
def Link.active (a : Link) (k : Nat) :=
  run hostRule (2*k) (draw (a.idle 0 ++ a.source))

structure Works (a : Link) : Prop where
  resting : ∀ t, run hostRule 2 (a.quiet t) = a.quiet (t+1)
  period : ∀ t, a.idle (t+2) = a.idle t
  transfer : a.active a.duration = draw (a.idle a.duration ++ a.target)

def Dormant (a : Link) (p : Point) : Prop := ∃ t, a.quiet t p.1 p.2 = true
def Busy (a : Link) (p : Point) : Prop := ∃ k ≤ a.duration, a.active k p.1 p.2 = true
def Far (A B : Point → Prop) : Prop := ∀ p, A p → ∀ q, B q → ¬ Close 4 p q

structure Independent (a b : Link) : Prop where
  idle : Far (Dormant a) (Dormant b)
  first : Far (Busy a) (Dormant b)
  second : Far (Dormant a) (Busy b)

theorem Far.symm {A B : Point → Prop} (h : Far A B) : Far B A := by
  intro p hp q hq hc
  exact h q hq p hp (by unfold Close at *; omega)

theorem Independent.symm {a b : Link} (h : Independent a b) : Independent b a :=
  ⟨h.idle.symm,h.second.symm,h.first.symm⟩

def chain (a b : Link) : Link :=
  ⟨a.source,b.target,a.duration+b.duration,fun t => a.idle t ++ b.idle (t-a.duration),
    fun p => a.fixed p ∨ b.fixed p,
    fun t p => a.moving t p ∨ b.moving (t-a.duration) p⟩

theorem union_draw (s t : Sites) : draw (s++t) = join (draw s) (draw t) := by
  funext x y
  simp [draw,join]

theorem chain_quiet (a b : Link) (t : Int) :
    (chain a b).quiet t = join (a.quiet t) (b.quiet (t-a.duration)) :=
  union_draw _ _

theorem twice (s t : Scene) (h : SeparateAt 4 s t) :
    run hostRule 2 (join s t) = join (run hostRule 2 s) (run hostRule 2 t) :=
  two 2 _ (light2 hostRule) (diagonal_blank _ (by decide)) _ _ h

theorem active_step (a : Link) (k : Nat) :
    a.active (k+1) = run hostRule 2 (a.active k) := by
  unfold Link.active
  rw [Nat.mul_succ]; exact iter_add _ _ _ _

theorem chain_first {a b : Link} (hb : Works b) (d : Independent a b)
    (k : Nat) (hk : k ≤ a.duration) :
    (chain a b).active k = join (a.active k) (b.quiet ((k:Int)-a.duration)) := by
  induction k with
  | zero =>
    change draw ((a.idle 0 ++ b.idle (0-a.duration)) ++ a.source) =
      join (draw (a.idle 0 ++ a.source)) (draw (b.idle (0-a.duration)))
    funext x y
    simp [draw,join,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
  | succ k ih =>
    rw [active_step,ih (by omega),twice,active_step,hb.resting,
      show ((k+1:Nat):Int)-a.duration=(k:Int)-a.duration+1 by omega]
    intro x y h u v g
    exact d.first (x,y) ⟨k,by omega,h⟩ (u,v) ⟨_,g⟩

theorem chain_second {a b : Link} (ha : Works a) (hb : Works b) (d : Independent a b)
    (e : a.target = b.source) (k : Nat) (hk : k ≤ b.duration) :
    (chain a b).active (a.duration+k) =
      join (a.quiet (a.duration+(k:Int))) (b.active k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,chain_first hb d _ (by omega),ha.transfer,e]
    change join (draw (a.idle a.duration ++ b.source)) (b.quiet _) =
      join (a.quiet _) (draw (b.idle 0 ++ b.source))
    funext x y
    simp [Link.quiet,draw,join,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
  | succ k ih =>
    rw [←Nat.add_assoc,active_step,ih (by omega),twice,active_step,ha.resting,
      show (a.duration:Int)+((k+1:Nat):Int)=(a.duration:Int)+k+1 by omega]
    intro x y h u v g
    exact d.second (x,y) ⟨_,h⟩ (u,v) ⟨k,by omega,g⟩

theorem chain_works {a b : Link} (ha : Works a) (hb : Works b) (d : Independent a b)
    (e : a.target = b.source) : Works (chain a b) := by
  constructor
  · intro t
    rw [chain_quiet,chain_quiet,twice,ha.resting,hb.resting,
        show t+1-a.duration=t-a.duration+1 by omega]
    intro x y h u v g
    exact d.idle (x,y) ⟨_,h⟩ (u,v) ⟨_,g⟩
  · intro t
    simp only [chain,ha.period,show t+2-a.duration=t-a.duration+2 by omega,hb.period]
  · change (chain a b).active (a.duration+b.duration) = _
    rw [chain_second ha hb d e _ (by omega),hb.transfer]
    simp [chain,Link.quiet,List.append_assoc,union_draw,show (a.duration:Int)+b.duration-a.duration=(b.duration:Int) by omega]

theorem chain_idle {a b : Link} {p : Point} (h : Dormant (chain a b) p) :
    Dormant a p ∨ Dormant b p := by
  obtain ⟨t,h⟩ := h
  rw [chain_quiet] at h
  exact (Bool.or_eq_true _ _).mp h |>.imp (fun g => ⟨_,g⟩) (fun g => ⟨_,g⟩)

theorem chain_busy {a b : Link} (ha : Works a) (hb : Works b) (d : Independent a b)
    (e : a.target = b.source) {p : Point} (h : Busy (chain a b) p) :
    Busy a p ∨ Dormant a p ∨ Busy b p ∨ Dormant b p := by
  obtain ⟨k,hk,h⟩ := h
  change k ≤ a.duration+b.duration at hk
  by_cases i : k ≤ a.duration
  · rw [chain_first hb d k i] at h
    rcases (Bool.or_eq_true _ _).mp h with g|g
    · exact .inl ⟨k,i,g⟩
    · exact .inr (.inr (.inr ⟨_,g⟩))
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a.duration ≤ k by omega)
    rw [chain_second ha hb d e n (by omega)] at h
    rcases (Bool.or_eq_true _ _).mp h with g|g
    · exact .inr (.inl ⟨_,g⟩)
    · exact .inr (.inr (.inl ⟨n,by omega,g⟩))

theorem chain_independent {a b c : Link} (hb : Works b) (hc : Works c)
    (d : Independent b c) (e : b.target = c.source)
    (ab : Independent a b) (ac : Independent a c) : Independent a (chain b c) := by
  constructor
  · intro p hp q hq
    exact (chain_idle hq).elim (ab.idle p hp q) (ac.idle p hp q)
  · intro p hp q hq
    exact (chain_idle hq).elim (ab.first p hp q) (ac.first p hp q)
  · intro p hp q hq
    rcases chain_busy hb hc d e hq with h|h|h|h
    · exact ab.second p hp q h
    · exact ab.idle p hp q h
    · exact ac.second p hp q h
    · exact ac.idle p hp q h

/-- A nonempty list of stages, represented by its head and tail. -/
def series (a : Link) : List Link → Link
  | [] => a
  | b::w => chain a (series b w)

def Matched (a : Link) : List Link → Prop
  | [] => True
  | b::w => a.target = b.source ∧ Matched b w

theorem series_source (a : Link) (w : List Link) : (series a w).source = a.source := by
  cases w <;> rfl

theorem series_works (a : Link) (w : List Link) (hw : ∀ b ∈ a::w, Works b)
    (hm : Matched a w) (hp : (a::w).Pairwise Independent) :
    Works (series a w) ∧
    (∀ c, (∀ b ∈ a::w, Independent c b) → Independent c (series a w)) := by
  induction w generalizing a with
  | nil =>
    exact ⟨hw a (by simp),fun c h => h a (by simp)⟩
  | cons b w ih =>
    obtain ⟨ab,hrest⟩ := List.pairwise_cons.mp hp
    obtain ⟨e,hm⟩ := hm
    obtain ⟨hb,fc⟩ := ih b (fun z hz => hw z (by simp [hz])) hm hrest
    have ha := hw a (by simp)
    have d := fc a ab
    have meet : a.target = (series b w).source := by rw [series_source,e]
    exact ⟨chain_works ha hb d meet,fun c h =>
      chain_independent ha hb d meet (h a (by simp)) (fc c (fun z hz => h z (by simp [hz])))⟩

end CA.Wire
