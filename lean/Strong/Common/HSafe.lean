import Host
import HMount
/-! Geometric criteria for serial hardware assembly. All projections are
doubled diagonal coordinates. A route need not have a bounded length. -/
namespace CA.Wire
open Gate
set_option maxHeartbeats 1500000

def Outside (a : Jack) (n : Nat) (c : Point) : Prop :=
  ∀ i : Int, 0 ≤ i → i ≤ n → ¬ Close 63 (alongLine a.p a.m i) c

def Clears (a : Jack) (n : Nat) (b : Box) : Prop :=
  a = b.exit ∨ a.next n = b.entry ∨ Outside a n b.center

theorem box_box {a b : Box} (ha : Checked a) (hb : Checked b)
    (h : ¬ Close 100 a.center b.center) : Independent a.wire b.wire := by
  have sep (p q : Point) (hp : Close 48 a.center p) (hq : Close 48 b.center q) :
      ¬ Close 4 p q := by unfold Close at *; omega
  exact ⟨fun p hp q hq => sep p q (ha.quiet p hp) (hb.quiet q hq),
    fun p hp q hq => sep p q (ha.active p hp) (hb.quiet q hq),
    fun p hp q hq => sep p q (ha.quiet p hp) (hb.active q hq)⟩

theorem ray_box {a : Jack} {n : Nat} {b : Box} (hb : Checked b) (h : Clears a n b) :
    Independent (ray a n) b.wire := by
  refine ⟨fun _ hp => False.elim (ray_sleep hp),?_,fun _ hp => False.elim (ray_sleep hp)⟩
  intro p hp q hq
  obtain ⟨k,hk,hp⟩ := ray_travel hp
  rcases h with e|e|e
  · rw [e] at hp
    exact hb.after _ (by omega) p hp q hq
  · have g := hb.before ((k:Int)-n) (by omega)
    rw [←e,at_next,show (n:Int)+((k:Int)-n)=k by omega] at g
    exact g p hp q hq
  · have hc := e (k:Int) (by omega) (by omega)
    have hx := ray_bound _ _ _ hp
    have hy := hb.quiet _ hq
    unfold Close at *
    omega

theorem ray_ray (a b : Jack) (n m : Nat) :
    Independent (ray a n) (ray b m) :=
  ⟨fun _ h => False.elim (ray_sleep h),fun _ _ _ h => False.elim (ray_sleep h),
   fun _ h => False.elim (ray_sleep h)⟩

inductive Stage where
  | gate (b : Box)
  | free (a : Jack) (n : Nat)

open Stage

def Stage.wire : Stage → Link
  | gate b => b.wire
  | free a n => ray a n

def Stage.entry : Stage → Jack
  | gate b => b.entry
  | free a _ => a

def Stage.exit : Stage → Jack
  | gate b => b.exit
  | free a n => a.next n

def Ready : Stage → Prop
  | gate b => Checked b
  | free _ _ => True

def Safe : Stage → Stage → Prop
  | gate a,gate b => ¬ Close 100 a.center b.center
  | free a n,gate b => Clears a n b
  | gate b,free a n => Clears a n b
  | _,_ => True

def Linked (a : Stage) : List Stage → Prop
  | [] => True
  | b::w => a.exit = b.entry ∧ Linked b w

def Staged (a : Stage) (w : List Stage) := series a.wire (w.map Stage.wire)

theorem stage_works (a : Stage) (h : Ready a) : Works a.wire := by
  cases a with
  | gate b => exact Checked.works h
  | free j n => exact ray_works j n

theorem stage_ind (a b : Stage) (ha : Ready a) (hb : Ready b) (h : Safe a b) :
    Independent a.wire b.wire := by
  cases a <;> cases b
  · exact box_box ha hb h
  · exact (ray_box ha h).symm
  · exact ray_box hb h
  · exact ray_ray _ _ _ _

theorem wired (a : Stage) (w : List Stage) (h : Linked a w) :
    Matched a.wire (w.map Stage.wire) := by
  induction w generalizing a with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨e,h⟩ := h
    refine ⟨?_,ih _ h⟩
    have eq := congrArg (fun x => Jack.showAt x 0) e
    cases a <;> cases b <;> exact eq

theorem stages_works (a : Stage) (w : List Stage)
    (h : ∀ b ∈ a::w, Ready b) (c : Linked a w) (d : (a::w).Pairwise Safe) :
    Works (Staged a w) := by
  apply (series_works _ _ _ (wired a w c) _).1
  · intro l hl
    change l ∈ (a::w).map Stage.wire at hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact stage_works _ (h _ hb)
  · change ((a::w).map Stage.wire).Pairwise Independent
    rw [List.pairwise_map]
    exact d.imp_of_mem (fun {x y} hx hy g => stage_ind _ _ (h x hx) (h y hy) g)

theorem staged_source (a : Stage) (w : List Stage) :
    (Staged a w).source = a.entry.showAt 0 := by
  rw [Staged,series_source]
  cases a <;> rfl

theorem serial_run {a : Link} (h : Works a) (b : Bool) :
    run hostRule (2*a.duration) (draw (a.idle 0 ++ onBit b a.source)) =
      draw (a.idle a.duration ++ onBit b a.target) := by
  cases b with
  | true => exact h.transfer
  | false =>
    simp only [onBit,Bool.false_eq_true,ite_false,List.append_nil]
    have ih (n : Nat) : run hostRule (2*n) (a.quiet 0) = a.quiet n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ,show run hostRule (2*n+2) (a.quiet 0) =
          run hostRule 2 (run hostRule (2*n) (a.quiet 0)) from iter_add _ _ _ _,ih,h.resting]
        simp
    exact ih _

end CA.Wire
