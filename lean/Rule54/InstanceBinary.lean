import Instance

/-! Binary instances (pattern occurrence, Appendix D). All parsing functions
are executable. The input table is finite, in increasing state order,
with the entry for false first. The two tape lists are nearest first. -/

namespace CA.Weak.InstanceBinary
open Rule54Lean

abbrev Bits := List Bool

/-- The k low bits, least significant first. -/
def low (n k : Nat) : Bits := List.ofFn (fun i : Fin k => n.testBit i.val)

/-- Prefix a positive number by one zero per binary digit after the first.
Only positive numbers occur in a serialised instance. -/
def gamma (n : Nat) : Bits :=
  List.replicate n.log2 false ++ true :: (low n n.log2).reverse

theorem gamma_length (n : Nat) : (gamma n).length = 2*n.log2+1 := by
  simp only [gamma,low,List.length_append,List.length_replicate,List.length_cons,
    List.length_reverse,List.length_ofFn]
  omega

private def value : Bits → Nat
  | [] => 0
  | b::bs => b.toNat + 2*value bs

private theorem value_low (n k : Nat) : value (low n k) + 2^k*(n/2^k) = n := by
  induction k generalizing n with
  | zero => simp [low,value]
  | succ k ih =>
    have form : low n (k+1) = n.testBit 0 :: low (n/2) k := by
      simp [low,List.ofFn_succ,Nat.testBit_succ]
    have bit : (n.testBit 0).toNat = n%2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [Nat.testBit_zero,h] <;> rfl
    rw [form,value,bit,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_assoc]
    have := ih (n/2)
    omega

/-- The decoder reads the leading zeros, the implicit high bit and
exactly that many low bits. -/
private def number : Bits → Nat → Option (Nat × Bits)
  | [], _ => none
  | false::xs, k => number xs (k+1)
  | true::xs, k =>
    if k ≤ xs.length then some (2^k + value (xs.take k).reverse, xs.drop k) else none

private theorem zeros (j k : Nat) (xs : Bits) :
    number (List.replicate j false ++ xs) k = number xs (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append,number,ih,show k + 1 + j = k + (j+1) by omega]

private theorem read_gamma (n : Nat) (hn : 0 < n) (xs : Bits) :
    number (gamma n ++ xs) 0 = some (n,xs) := by
  let k := n.log2
  have d : n/2^k = 1 := by
    have lo := Nat.log2_self_le (n:=n) (by omega)
    have hi := (Nat.log2_lt (n:=n) (k:=k+1) (by omega)).mp (by exact Nat.lt_succ_self k)
    rw [Nat.pow_succ'] at hi
    have a : 1 ≤ n/2^k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by simpa [k] using lo)
    have b : n/2^k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hi
    omega
  have v := value_low n k
  rw [d,Nat.mul_one,Nat.add_comm] at v
  have len : (low n k).reverse.length = k := by simp [low]
  rw [gamma,List.append_assoc,zeros,Nat.zero_add,List.cons_append,number]
  change (if k ≤ ((low n k).reverse ++ xs).length then _ else _) = _
  rw [if_pos (by simp [low])]
  have split (a b : Bits) (h : a.length = k) : (a++b).take k = a ∧ (a++b).drop k = b := by
    rw [←h]
    simp
  rw [(split _ _ len).1,(split _ _ len).2,List.reverse_reverse,v]

def entry {n : Nat} : Option (Tag.Move (Fin n)) → Bits
  | none => [false]
  | some u => true :: u.write :: (u.dir == .right) :: gamma (u.next.val+1)

def rows {n : Nat} : {k : Nat} → (Fin k → Bool → Option (Tag.Move (Fin n))) → Bits
  | 0, _ => []
  | _+1, f => entry (f 0 false) ++ entry (f 0 true) ++ rows (fun i => f i.succ)

def header {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) : Bits :=
  gamma n ++ rows M ++ gamma (i.val+1)

def listed (xs : Bits) : Bits := gamma (xs.length+1) ++ xs

def encode (z : Instance) : Bits :=
  header z.machine z.state ++ [z.tape.head] ++ listed z.tape.left ++ listed z.tape.right

private def state (n : Nat) (xs : Bits) : Option (Fin n × Bits) := do
  let (a,ys) ← number xs 0
  if h : a-1 < n then some (⟨a-1,h⟩,ys) else none

private theorem read_state {n : Nat} (i : Fin n) (xs : Bits) :
    state n (gamma (i.val+1) ++ xs) = some (i,xs) := by
  simp [state,read_gamma _ (Nat.succ_pos _),i.isLt]

private def instruction (n : Nat) : Bits → Option (Option (Tag.Move (Fin n)) × Bits)
  | false::xs => some (none,xs)
  | true::b::d::xs => do
    let (i,ys) ← state n xs
    return (some ⟨b,if d then .right else .left,i⟩,ys)
  | _ => none

private theorem read_entry {n : Nat} (u : Option (Tag.Move (Fin n))) (xs : Bits) :
    instruction n (entry u ++ xs) = some (u,xs) := by
  rcases u with _ | ⟨b,d,i⟩
  · rfl
  cases d <;> simp only [entry,List.cons_append,instruction,read_state] <;> rfl

private def table (n : Nat) :
    (k : Nat) → Bits → Option ((Fin k → Bool → Option (Tag.Move (Fin n))) × Bits)
  | 0, xs => some (Fin.elim0,xs)
  | k+1, xs => do
    let (off,a) ← instruction n xs
    let (on,b) ← instruction n a
    let (t,c) ← table n k b
    return (Fin.cases (fun v => if v then on else off) t,c)

private theorem read_rows {n k : Nat} (f : Fin k → Bool → Option (Tag.Move (Fin n))) (xs : Bits) :
    table n k (rows f ++ xs) = some (f,xs) := by
  induction k with
  | zero =>
    have e : @Fin.elim0 (Bool → Option (Tag.Move (Fin n))) = f :=
      funext fun i => Fin.elim0 i
    rw [table,e]
    rfl
  | succ k ih =>
    have e : (Fin.cases (motive := fun _ => Bool → Option (Tag.Move (Fin n)))
        (fun b => if b then f 0 true else f 0 false) (fun i => f i.succ)) = f := by
      funext i b
      cases i using Fin.cases with
      | zero => cases b <;> rfl
      | succ j => rfl
    simp only [rows,List.append_assoc,table,read_entry,Option.bind_eq_bind,Option.bind_some,ih]
    rw [e]
    rfl

private def readList (xs : Bits) : Option (Bits × Bits) := do
  let (a,ys) ← number xs 0
  if a-1 ≤ ys.length then some (ys.take (a-1),ys.drop (a-1)) else none

private theorem read_listed (a b : Bits) : readList (listed a ++ b) = some (a,b) := by
  simp [readList,listed,List.append_assoc,read_gamma _ (Nat.succ_pos _)]

private def parse (xs : Bits) : Option Instance := do
  let (n,a) ← number xs 0
  let (M,b) ← table n n a
  let (i,c) ← state n b
  let head :: d := c | none
  let (l,e) ← readList d
  let (r,[]) ← readList e | none
  return ⟨n,M,i,⟨l,head,r⟩⟩

private theorem parse_encode (z : Instance) : parse (encode z) = some z := by
  rcases z with ⟨n,M,i,⟨l,b,r⟩⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have last : readList (listed r) = some (r,[]) := by simpa using read_listed r []
  simp only [parse,encode,header,List.append_assoc,List.nil_append,
    read_gamma _ hn,Option.bind_eq_bind,Option.bind_some,read_rows,read_state,List.cons_append,read_listed,last]
  rfl

/-- Check the canonical representation, including exact exhaustion.
This also rejects any redundant or ambiguous representation. -/
def decode (xs : Bits) : Option Instance := do
  let z ← parse xs
  if encode z = xs then some z else none

theorem decode_encode (z : Instance) : decode (encode z) = some z := by
  simp [decode,parse_encode]

theorem decode_iff {xs : Bits} {z : Instance} : decode xs = some z ↔ encode z = xs := by
  constructor
  · unfold decode
    cases h : parse xs with
    | none => simp
    | some u =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · exact fun e => Option.some.inj e ▸ ‹encode u = xs›
      · simp
  · rintro rfl
    exact decode_encode _

theorem encode_injective {z u : Instance} (h : encode z = encode u) : z = u :=
  Option.some.inj ((decode_encode z).symm.trans (h ▸ decode_encode u))

def haltingCode (bits : Bits) : Prop := ∃ z, decode bits = some z ∧ z.halts

/-- The malformed-input branch copies each symbol and moves right forever.
An empty list of live sites would be wrong on a blinking background. -/
private def loop : Instance :=
  ⟨1, fun q b => some ⟨b,.right,q⟩, 0, ⟨[],false,[]⟩⟩

private theorem loop_diverges : ¬ loop.halts := by
  have forever (k : Nat) (z : Fin 1 × SourceMachine.Tape) :
      ¬ Tag.StopsIn (U15Universal.sourceStep loop.machine) k z := by
    induction k generalizing z with
    | zero =>
      intro h
      cases h with
      | stop h => simp [U15Universal.sourceStep,loop] at h
    | succ k ih =>
      intro h
      cases h with
      | more _ h => exact ih _ h
  exact fun ⟨k,h⟩ => forever k _ h

/-- A total map from bit strings to source instances. -/
def read (bits : Bits) : Instance := (decode bits).getD loop

theorem read_encode (z : Instance) : read (encode z) = z := by
  simp [read,decode_encode]

theorem read_halts (bits : Bits) : (read bits).halts ↔ haltingCode bits := by
  unfold read haltingCode
  cases decode bits <;> simp [loop_diverges]

end CA.Weak.InstanceBinary
