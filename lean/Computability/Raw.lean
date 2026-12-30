import Computability.Serialization

/-! # A primitive recursive enumeration of finite machine inputs

An input has two entries per row and at least one row. The state numbers
in this auxiliary enumeration are reduced modulo the row count. Thus every
witness denotes a valid machine, and a machine with in-range numbers is
unchanged. This is distinct from parsing the external binary format, which
rejects out-of-range numbers. -/

namespace CA.Effective.Raw
open Rule54Lean SourceMachine Primrec Weak.InstanceBinary

/-- Write bit, direction (true is right), successor number. -/
abbrev Entry := Option (Bool × Bool × ℕ)
abbrev Row := Entry × Entry
abbrev Table := Row × List Row
/-- Control state, left list, scanned bit, right list. -/
abbrev Config := ℕ × Bits × Bool × Bits
abbrev Input := Table × Config

def table (p : Table) : List Row := p.1 :: p.2

def count (p : Table) : ℕ := p.2.length + 1

theorem count_pos (p : Table) : 0 < count p := Nat.succ_pos _

def state (p : Table) (q : ℕ) : Fin (count p) :=
  ⟨q % count p, Nat.mod_lt _ (count_pos p)⟩

def entry (p : Table) (a : Entry) : Option (Tag.Move (Fin (count p))) :=
  a.map fun u => ⟨u.1,if u.2.1 then .right else .left,state p u.2.2⟩

def select (p : Table) (i : ℕ) (b : Bool) : Entry :=
  let r := (table p).getD i (none,none)
  bif b then r.2 else r.1

def machine (p : Table) : Tag.Machine (Fin (count p)) :=
  fun i b => entry p (select p i.val b)

def start (p : Table) (x : Config) : Fin (count p) × Tape :=
  (state p x.1,⟨x.2.1,x.2.2.1,x.2.2.2⟩)

def toInstance (v : Input) : Weak.Instance :=
  ⟨count v.1,machine v.1,(start v.1 v.2).1,(start v.1 v.2).2⟩

def serialize (v : Input) := Weak.InstanceBinary.encode (toInstance v)

theorem table_prim : Primrec table := list_cons.comp fst snd

theorem count_prim : Primrec count := succ.comp (list_length.comp snd)

theorem select_prim : Primrec fun z : Table × ℕ × Bool => select z.1 z.2.1 z.2.2 := by
  have h := (list_getD ((none,none) : Row)).comp (table_prim.comp (fst (β := ℕ × Bool)))
    (fst.comp snd)
  exact Primrec.cond (snd.comp snd) (snd.comp h) (fst.comp h)

def rawEntry {n : ℕ} (a : Option (Tag.Move (Fin n))) : Entry :=
  a.map fun u => (u.write,u.dir == .right,u.next.val)

def rawRows {n : ℕ} (M : Tag.Machine (Fin n)) : List Row :=
  List.ofFn fun i => (rawEntry (M i false),rawEntry (M i true))

def represent (z : Weak.Instance) : Input :=
  let rs := rawRows z.machine
  ((rs.headD (none,none),rs.tail),z.state.val,z.tape.left,z.tape.head,z.tape.right)

theorem table_represent (z : Weak.Instance) :
    table (represent z).1 = rawRows z.machine := by
  have h : 0 < (rawRows z.machine).length := by
    rw [rawRows,List.length_ofFn]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) z.state.isLt
  simp only [represent,table]
  cases e : rawRows z.machine with
  | nil => simp [e] at h
  | cons => rfl

theorem count_represent (z : Weak.Instance) : count (represent z).1 = z.n := by
  change (table (represent z).1).length = _
  rw [table_represent,rawRows,List.length_ofFn]

theorem entry_rawEntry (p : Table) (a : Option (Tag.Move (Fin (count p)))) :
    entry p (rawEntry a) = a := by
  rcases a with _ | ⟨b,d,i⟩
  · rfl
  have e : state p i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  cases d <;> simp [rawEntry,entry,e]

private theorem reconstruct {n : ℕ} (p : Table) (M : Tag.Machine (Fin n))
    (q : Fin n) (t : Tape) (hc : count p = n) (hp : table p = rawRows M) :
    toInstance (p,q.val,t.left,t.head,t.right) = ⟨n,M,q,t⟩ := by
  subst n
  have same : machine p = M := by
    funext i b
    cases b <;> simp only [machine,select,hp,rawRows,List.getD,List.getElem?_ofFn,
      dif_pos i.isLt,Option.getD_some] <;> exact entry_rawEntry p _
  have first : state p q.val = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  simp only [toInstance,start,same,first]

theorem toInstance_represent (z : Weak.Instance) : toInstance (represent z) = z :=
  reconstruct _ z.machine z.state z.tape (count_represent z) (table_represent z)

end CA.Effective.Raw
