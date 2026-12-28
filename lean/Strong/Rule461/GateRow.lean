import GateCell
import GateTable
import Board

/-! A concrete physical controller row. All 1,292 owners are placed at
their actual pitch, timed in 2^160-step slots and linked to the streams
of CA.Board. The 1,936 intervening routes, bank accesses and loader
remain separate components. -/
namespace CA.Gate.Node.Row
open Assembly Fabric
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

structure Run where
  e : Nat → Board.Env
  start : ∀ i, 2 ≤ i → i < 48 → e 0 i = false
  tick : ∀ q i, 2 ≤ i → i < 48 → e (q+1) i = Board.feedback (e q) i

def Run.s (a : Run) : Streams := fun i q => Board.signal (a.e q) i
theorem Run.zero (a : Run) (q : Nat) : a.s 0 q = false :=
  (Board.constant (a.e q)).1
theorem Run.one (a : Run) (q : Nat) : a.s 1 q = true :=
  (Board.constant (a.e q)).2

def model (i d f : Nat) : Cell :=
  if i=0 then ⟨i,d,.fork,.clock,.clock,1⟩
  else if i=1 then ⟨i,d,.veto,.line 165,.line 0,0⟩
  else if i < 48 then ⟨i,d,.veto,.line 0,.hold (Board.driver i),i⟩
  else if i < 667 then
    ⟨i,d,.veto,.line (Board.legs (i+19)).1,.line (Board.legs (i+19)).2,i+19⟩
  else ⟨i,d,.fork,.line f,.line 0,f⟩

def cell (i : Index) := model i.val (entry i).1 (entry i).2

theorem label (i : Index) : (cell i).i = i.val := by
  unfold cell model
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem model_valid (i d f : Nat) (h : if i=0 then d=0 else 30720<d ∧ d<38912) :
    (model i d f).valid := by
  unfold model
  split
  · rename_i hi
    simp [hi] at h
    simp [Cell.valid,Cell.d,h,Tap.ok,Tap.clock,Node.Q]
  · rename_i hi
    simp [hi] at h
    have low : 112 ≤ d*Trunk.pitch := by unfold Trunk.pitch; omega
    have high : d*Trunk.pitch + 256 < Node.Q := by unfold Trunk.pitch Node.Q; omega
    split
    · simp [Cell.valid,Cell.d,Tap.ok,Tap.line,low,high]
    split
    · simp [Cell.valid,Cell.d,Tap.ok,Tap.line,Tap.hold,low,high]
    split <;> simp [Cell.valid,Cell.d,Tap.ok,Tap.line,low,high]

theorem valid (i : Index) : (cell i).valid := by
  apply model_valid
  have h := table_valid i
  unfold legal at h
  split
  · rename_i hi
    simpa [hi] using h
  · rename_i hi
    simp [hi] at h
    exact h.1

theorem model_law (a : Run) (i d f : Nat) : (model i d f).equation a.s := by
  intro q
  unfold model
  split
  · change a.s 1 q = Tap.clock.value a.s q
    simp [Tap.clock,Tap.value,a.one]
  split
  · change a.s 0 q = (a.s 0 q && !a.s 165 q)
    simp [a.zero]
  split
  · rename_i hi
    change a.s i q = ((Tap.hold (Board.driver i)).value a.s q && !a.s 0 q)
    have lo : 2 ≤ i := by omega
    rw [a.zero]
    change Board.signal (a.e q) i = _
    rw [Board.input _ i lo (by omega)]
    cases q with
    | zero => simp [Tap.value,Tap.hold,a.start i lo hi]
    | succ q => simp [Tap.value,Tap.hold,a.tick q i lo hi,Board.registers _ i lo hi,Run.s]
  split
  · exact Board.equations _ (i+19) (by omega) (by omega)
  · rfl

def part (a : Run) (i : Index) := (cell i).part a.s (valid i)

theorem input (a : Run) (i : Index) (t : Nat) :
    (part a i).receive t = present a.s t (cell i).inputs :=
  Cell.source _ _ _ a.zero _

theorem output (a : Run) (i : Index) (t : Nat) :
    (part a i).emit t = present a.s t (cell i).outputs :=
  Cell.target _ _ _ a.zero (model_law a _ _ _) _

theorem apart (a : Run) (i j : Index) (h : i ≠ j) :
    Apart (part a i) (part a j) := by
  apply Cell.disjoint
  rw [label,label]
  exact fun e => h (Fin.ext e)

theorem dark (a : Run) (i : Index) (ne : i.val ≠ 1) (t : Nat) :
    front (part a i) t 0 0 = false := by
  apply Cell.dark
  rw [label]
  exact ne

def all (a : Run) := (List.finRange 1292).map (part a)

theorem no_dup (m : Nat) : (List.finRange m).Pairwise (· ≠ ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ,List.pairwise_cons,List.pairwise_map]
    constructor
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      intro e
      exact Nat.succ_ne_zero j.val (congrArg Fin.val e.symm)
    · exact ih.imp (by
        intro i j ne e
        exact ne (Fin.ext (Nat.succ.inj (congrArg Fin.val e))))

theorem contains (m : Nat) (i : Fin m) : i ∈ List.finRange m := by
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem all_apart (a : Run) : (all a).Pairwise Apart := by
  rw [all,List.pairwise_map]
  exact (no_dup 1292).imp (fun h => apart a _ _ h)

theorem boot (a : Run) : front (part a 0) 0 =
    draw (pose (position (translate 1) 0 .fork) .eye
      (forkRest461 ++ pose (-26,-19) .eye H)) := by
  exact Station.clock_start ((cell 0).station a.s) rfl rfl rfl

theorem rest (a : Run) (i : Index) (h : i.val ≠ 0) :
    front (part a i) 0 = draw (pose (cell i).p .eye (gate (cell i).kind).rest) := by
  apply Station.rest_start ((cell i).station a.s)
  · have hi := table_valid i
    simp [legal,h] at hi
    have he : (cell i).slot = (entry i).1 := by
      unfold cell model
      split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
    change 256 ≤ (cell i).slot * Trunk.pitch
    rw [he]
    unfold Trunk.pitch
    omega
  · exact (valid i).1
  · change (cell i).slot * Trunk.pitch % 2 = 0
    unfold Trunk.pitch
    omega

theorem scene (a : Run) (i : Index) (t : Nat) :
    front (part a i) t = ((cell i).station a.s).startAt t := rfl

theorem detect (a : Run) :
    (∃ t, front (part a 1) t 0 0 = true) ↔ ∃ q, Board.out_halt (a.e q) = true := by
  let n := (cell 1).station a.s
  have p : n.p = observeOrigin := centered 1
  have lo : 256 ≤ (cell 1).d := by decide +kernel
  have obs := n.detector (by rfl) (fun q => a.zero q) lo
  have loc : n.sample = (0,0) := by unfold Station.sample; rw [p]; rfl
  rw [loc] at obs
  have receiver : n.a = a.s 165 := rfl
  rw [receiver] at obs
  have halt : ∀ q, Board.out_halt (a.e q) = a.s 165 q := by intro q; rfl
  simp only [halt,scene]
  exact obs

#print axioms valid
#print axioms input
#print axioms output
#print axioms all_apart
#print axioms boot
#print axioms rest
#print axioms detect
end CA.Gate.Node.Row
