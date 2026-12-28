import HContactBase
/-! A finite address space for external contacts. Each claim is verified
at its own list position. A coverage mask discharges the reverse inclusion. -/
namespace CA.Fabric.Path
open Gate Gate.Node
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def gates (tx : Bool) (i : Fin 1292) :=
  if tx then (Row.cell i).outputs else (Row.cell i).inputs
def loads (tx : Bool) (i : Fin 10) := if tx then [load i] else []
def banks (tx : Bool) (i : Fin 9) :=
  if tx then
    replies i :: (Echo.Port.Cross.Layout.routes i).map fun w =>
      portTag i (w.pos (w.t+128)) w.dir (w.t+144) (crossId w.bus)
  else
    probes i :: write i ++ ((Echo.Port.Cross.Layout.routes i).map fun w =>
      portTag i (w.pos (w.t-128)) w.dir (w.t-112) (crossId w.bus))

def catalog (tx : Bool) := if tx then allSends else allReceives

theorem catalog_mem (tx : Bool) (x : Contact) : x ∈ catalog tx ↔
    (∃ i, x ∈ gates tx i) ∨ (∃ i, x ∈ loads tx i) ∨ (∃ i, x ∈ banks tx i) := by
  cases tx <;> simp [catalog,allSends,allReceives,bankSends,bankReceives,gateSends,
    gateReceives,loaderSends,List.mem_flatMap,gates,loads,banks,
    eq_comm]
  all_goals simp [Row.contains]

def find (tx : Bool) (n : Nat) : Option Contact :=
  if h : n/2 < 1292 then (gates tx ⟨n/2,h⟩)[n%2]?
  else if g : n-2584 < 10 then (loads tx ⟨n-2584,g⟩)[0]?
  else if b : (n-2594)/40 < 9 then (banks tx ⟨(n-2594)/40,b⟩)[(n-2594)%40]?
  else none

theorem from_catalog (tx : Bool) (n : Nat) (x : Contact) (h : find tx n = some x) :
    x ∈ catalog tx := by
  rw [catalog_mem]
  unfold find at h
  split at h
  · exact .inl ⟨_,List.mem_of_getElem? h⟩
  split at h
  · exact .inr (.inl ⟨_,List.mem_of_getElem? h⟩)
  split at h
  · exact .inr (.inr ⟨_,List.mem_of_getElem? h⟩)
  contradiction

def tag (tx : Bool) (s : Span) := if tx then s.leftTag else s.rightTag
def tagSet (tx : Bool) (w : List Span) := w.map (tag tx)

def codeMask : List Nat → Nat
  | [] => 0
  | k::ks => (2^k) ||| codeMask ks

def conforms (tx : Bool) : List Nat → List Span → Bool
  | [],[] => true
  | k::ks,s::ss => decide (find tx k = some (tag tx s)) && conforms tx ks ss
  | _,_ => false

structure Ledger (tx : Bool) (w : List Span) (m : Nat) : Prop where
  sound : ∀ x ∈ tagSet tx w, x ∈ catalog tx
  through : ∀ k, m.testBit k = true → ∃ x ∈ tagSet tx w, find tx k = some x

theorem checked_refs (tx : Bool) (w : List Span) (keys : List Nat)
    (h : conforms tx keys w = true) : Ledger tx w (codeMask keys) := by
  induction keys generalizing w with
  | nil =>
    cases w with
    | nil => constructor <;> simp [tagSet,codeMask]
    | cons => contradiction
  | cons k ks ih =>
    cases w with
    | nil => contradiction
    | cons s ss =>
      simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at h
      have tail := ih _ h.2
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|r
        · exact from_catalog _ _ _ h.1
        · exact tail.sound _ r
      · intro n e
        simp only [codeMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
          decide_eq_true_eq] at e
        rcases e with rfl|p
        · exact ⟨_,List.mem_cons_self,h.1⟩
        obtain ⟨x,hx,v⟩ := tail.through _ p
        exact ⟨x,List.mem_cons_of_mem _ hx,v⟩

theorem Ledger.join {tx : Bool} {v w : List Span} {m n : Nat}
    (l : Ledger tx v m) (r : Ledger tx w n) : Ledger tx (v++w) (m ||| n) := by
  constructor
  · intro x h
    simp only [tagSet,List.map_append,List.mem_append] at h
    exact h.elim (l.sound x) (r.sound x)
  · intro k h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    simp only [tagSet,List.map_append,List.mem_append]
    rcases h with t|t
    · obtain ⟨x,g,e⟩ := l.through _ t
      exact ⟨x,.inl g,e⟩
    · obtain ⟨x,g,e⟩ := r.through _ t
      exact ⟨x,.inr g,e⟩

def presentAt (tx : Bool) (m : Nat) (k : Nat) : List Contact → Bool
  | [] => true
  | x::xs => (m.testBit k && decide (find tx k = some x)) && presentAt tx m (k+1) xs

theorem present_mem {tx : Bool} {w : List Span} {m : Nat}
    (h : Ledger tx w m) (k : Nat) (l : List Contact)
    (ok : presentAt tx m k l = true) : ∀ x ∈ l, x ∈ tagSet tx w := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    simp only [presentAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · obtain ⟨y,hy,g⟩ := h.through _ ok.1.1
      exact Option.some.inj (g.symm.trans ok.1.2) ▸ hy
    exact ih _ ok.2 x tail

def Complete (tx : Bool) (m : Nat) : Prop :=
  (∀ i : Fin 1292, presentAt tx m (2*i.val) (gates tx i) = true) ∧
  (∀ i : Fin 10, presentAt tx m (2584+i.val) (loads tx i) = true) ∧
  (∀ i : Fin 9, presentAt tx m (2594+40*i.val) (banks tx i) = true)

theorem Ledger.equiv {tx : Bool} {w : List Span} {m : Nat}
    (a : Ledger tx w m) (h : Complete tx m) (x : Contact) :
    x ∈ tagSet tx w ↔ x ∈ catalog tx := by
  refine ⟨a.sound x,?_⟩
  rw [catalog_mem]
  rintro (⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩)
  · exact present_mem a _ _ (h.1 i) _ hi
  · exact present_mem a _ _ (h.2.1 i) _ hi
  · exact present_mem a _ _ (h.2.2 i) _ hi

end CA.Fabric.Path
