import Epoch
import GateAssembly
import HTrain

/-! Ballistic H packets on the memory ports, in the whole plane. Time u
is measured in diagonal steps relative to qQ. Coordinates include the
common (20,20) displacement of the memory checker. -/
namespace CA.Echo.Port.Lead
open Gate.Assembly Diagonal.Pair.Echo
open Gate (draw packet)
set_option maxHeartbeats 1500000

def north (u : Int) (b : Bool) : C := draw (packet (20+u,21-u) .Y b)
def south (u : Int) (b : Bool) : C := draw (packet (21-u,20+u) .X b)
def beam (s u : Int) (b : Bool) : C := draw (packet (18+s+u,25+s-u) .Y b)

def pair (u : Int) (b : Bool) := join (north u b) (south u b)
def inbound (s u : Int) (w a : Bool) := join (pair u w) (beam s u a)

theorem north_step (r : Nat) (hr : r ∈ [453,461]) (u : Int) (b : Bool) :
    Gate.run r 2 (north u b) = north (u+1) b := by
  unfold north
  rw [Gate.packet_step r hr]
  congr 2
  simp only [Gate.alongLine,Gate.Frame.act]
  congr 1 <;> omega

theorem south_step (r : Nat) (hr : r ∈ [453,461]) (u : Int) (b : Bool) :
    Gate.run r 2 (south u b) = south (u+1) b := by
  unfold south
  rw [Gate.packet_step r hr]
  congr 2
  simp only [Gate.alongLine,Gate.Frame.act]
  congr 1 <;> omega

theorem beam_step (r : Nat) (hr : r ∈ [453,461]) (s u : Int) (b : Bool) :
    Gate.run r 2 (beam s u b) = beam s (u+1) b := by
  unfold beam
  rw [Gate.packet_step r hr]
  congr 2
  simp only [Gate.alongLine,Gate.Frame.act]
  congr 1 <;> omega

private theorem packet_support (p : Gate.Point) (m : Gate.Frame) (dir : m=.X ∨ m=.Y)
    (b : Bool) (x y : Int) (h : draw (packet p m b) x y = true) :
    p.1+p.2-1 ≤ x+y ∧ x+y ≤ p.1+p.2+1 ∧
      (m=.Y → p.1-p.2+1 ≤ x-y ∧ x-y ≤ p.1-p.2+7) ∧
      (m=.X → p.1-p.2-7 ≤ x-y ∧ x-y ≤ p.1-p.2-1) := by
  cases b
  · contradiction
  have t : (x,y) ∈ Gate.pose p m Gate.H := of_decide_eq_true h
  obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp t
  have bounds : ∀ z ∈ Gate.H, -1 ≤ z.1-z.2 ∧ z.1-z.2 ≤ 1 ∧
      1 ≤ z.1+z.2 ∧ z.1+z.2 ≤ 7 := by decide
  have ok := bounds (a,b) mem
  rcases dir with rfl|rfl <;> simp [Gate.Frame.act] at eq ok ⊢ <;> omega

theorem pair_support (u : Int) (b : Bool) (x y : Int) (h : pair u b x y = true) :
    b = true ∧ 40 ≤ x+y ∧ x+y ≤ 42 ∧
      ((2*u ≤ x-y ∧ x-y ≤ 2*u+6) ∨ (-2*u-6 ≤ x-y ∧ x-y ≤ -2*u)) := by
  cases b
  · contradiction
  constructor
  · rfl
  rcases Bool.or_eq_true_iff.mp h with n|d
  · have := packet_support (20+u,21-u) .Y (.inr rfl) true x y n
    simp at this
    omega
  · have := packet_support (21-u,20+u) .X (.inl rfl) true x y d
    simp at this
    omega

theorem beam_support (s u : Int) (b : Bool) (x y : Int) (h : beam s u b x y = true) :
    b = true ∧ 42+2*s ≤ x+y ∧ x+y ≤ 44+2*s ∧ 2*u-6 ≤ x-y ∧ x-y ≤ 2*u := by
  cases b
  · contradiction
  have := packet_support (18+s+u,25+s-u) .Y (.inr rfl) true x y h
  simp at this
  exact ⟨rfl,by omega,by omega,by omega,by omega⟩

theorem pair_step (r : Nat) (hr : r ∈ [453,461]) (u : Int) (hu : u ≤ -5) (b : Bool) :
    Gate.run r 2 (pair u b) = pair (u+1) b := by
  have sep : SeparateAt (2+2) (north u b) (south u b) := by
    intro x y h i j k close
    have a := packet_support (20+u,21-u) .Y (.inr rfl) b x y h
    have d := packet_support (21-u,20+u) .X (.inl rfl) b i j k
    simp [Gate.Close] at a d close
    omega
  unfold pair
  rw [two _ _ (Gate.light2 r) (diagonal_blank _ hr) _ _ sep,north_step r hr,south_step r hr]

private theorem packed (s : Nat) (z : Gate.Sites)
    (inside : ∀ p ∈ z, 0 ≤ p.1 ∧ p.1 < 40 ∧ 0 ≤ p.2 ∧ p.2 < 40)
    (check : ∀ i j : Fin 40, s.testBit (j.val*40+i.val) = draw z i.val j.val) :
    live s = draw z := by
  funext x y
  simp only [live,Sparse461.pic,Sparse461.fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt]
  split
  · have := check ⟨x.toNat,by omega⟩ ⟨y.toNat,by omega⟩
    simpa [Int.toNat_of_nonneg (show 0 ≤ x by omega),
      Int.toNat_of_nonneg (show 0 ≤ y by omega)] using this
  · have ne : (x,y) ∉ z := by
      intro h
      have := inside (x,y) h
      simp only at this
      omega
    simp [draw,ne]

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem write_eq (b : Bool) : writeCut b = pair (-4) b := by
  cases b
  · rfl
  let z := packet (16,25) .Y true ++ packet (25,16) .X true
  have eq : live (top ||| bottom) = draw z := packed _ _ (by decide +kernel) (by decide +kernel)
  change live (top ||| bottom) = join (draw (packet (16,25) .Y true)) (draw (packet (25,16) .X true))
  rw [eq]
  funext x y
  simp [z,join,draw]

theorem probe_eq : live CA.Echo.probe = beam 0 (-2) true :=
  packed _ (packet (16,27) .Y true) (by decide +kernel) (by decide +kernel)

theorem through_eq : live through = beam 0 5 true :=
  packed _ (packet (23,20) .Y true) (by decide +kernel) (by decide +kernel)

theorem move_beam (s u : Int) : move s (beam 0 u true) = beam s u true := by
  funext x y
  unfold move beam
  simp only [packet,Gate.onBit,ite_true,Gate.draw_pose,Gate.shift]
  rw [show x-s-(18+0+u)=x-(18+s+u) by omega,
      show y-s-(25+0-u)=y-(25+s-u) by omega]

theorem read_eq (s : Int) (b : Bool) : readCut s b = beam s (-2) b := by
  cases b
  · rfl
  change move s (live CA.Echo.probe) = _
  rw [probe_eq,move_beam]

theorem send_eq (s : Int) (b : Bool) : send s b = beam s 5 b := by
  cases b
  · rfl
  change move s (live through) = _
  rw [through_eq,move_beam]

#print axioms pair_step
#print axioms write_eq
#print axioms read_eq
#print axioms send_eq
end CA.Echo.Port.Lead
