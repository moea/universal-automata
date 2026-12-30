import AlarmGrid
import PlanarPacket
import TuringLogspace

/-! A one-work-tape printer for the common intrinsic-host input. The
three fields give the interpreter tape in increasing spatial order. -/
namespace CA.Weak.FourCells
open Rule54Lean SourceMachine UniversalCheckpoint Detector.Loader

def serialize (t : Tape) : List Bool :=
  packet (t.left.reverse, [t.head], t.right)

/-- The head starts at coordinate zero in interpreter state zero.
The decoder is independent of the machine, input and host rule. -/
def decode (bits : List Bool) : Int → AlarmMachine.Cell :=
  let (l,m,r) := unpack bits
  AlarmMachine.row 0 0 ⟨l.reverse, digit m 0, r⟩

theorem decode_serialize (t : Tape) :
    decode (serialize t) = AlarmMachine.row 0 0 t := by
  simp only [decode, serialize, unpack_packet, List.reverse_reverse]
  rfl

variable {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)

/-- The program on the left and the initial scan are fixed. Only the
right ray needs to be generated from the input word. -/
theorem generates_packet : Generates (fun v => serialize (initialTape M (i,inputTape v))) := by
  have scan (v : List Bool) : (initialTape M (i,inputTape v)).head = false := rfl
  simp only [serialize, packet, left_fixed, scan]
  have right := ((generates_right M i).expand (fun b => [false,b])).append
    (Generates.fixed [true])
  exact (Generates.fixed (field (machineLeft M).reverse)).append
    ((Generates.fixed (field [false])).append right)

theorem packet_bound (v : List Bool) :
    (serialize (initialTape M (i,inputTape v))).length ≤
      96*v.length + 2*(machineLeft M).length + 960*n + 157 := by
  rw [serialize, packet_length, List.length_reverse, left_fixed, List.length_singleton]
  have h := tape_upper M i (inputTape v)
  simp only [inputTape, List.length_nil, List.length_tail] at h
  unfold inputTape
  omega

theorem printed :
    ∃ f, Detector.TM.TuringLogspace f ∧
      (∃ B : Nat, ∀ v : List Bool, (f v).length ≤ B*(v.length+1)) ∧
      ∀ v : List Bool, decode (f v) = AlarmMachine.start ⟨n,M,i,inputTape v⟩ := by
  refine ⟨_, (generates_packet M i).printable.to_turing, ?_, fun v => decode_serialize _⟩
  let B := 2*(machineLeft M).length + 960*n + 157
  refine ⟨B, fun v => Nat.le_trans (packet_bound M i v) ?_⟩
  have := Nat.mul_le_mul_right v.length (show 96 ≤ B by unfold B; omega)
  rw [Nat.mul_succ]
  unfold B at *
  omega

end CA.Weak.FourCells
