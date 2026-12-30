import DistinctObservers
import PixelAccess
import ChangePrinter

/-! Literal planar starts for each fixed binary source. Geometry and cost
are established for the same plane on which the three tests are proved.
The final substitution of a single interpreter is in Computability.TheoremL. -/
namespace CA.Weak.Literal
open Rule54Lean Detector Detector.Loader InstanceBinary Rectangles

/-- A source with fixed table and state. Only the initial tape varies. -/
def accepts {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (v : Bits) :=
  ∃ k, Tag.StopsIn (U15Universal.sourceStep M) k (i,inputTape v)

def OnTapesAt (k : Nat) (fixed : Prop) (r : Rule) : Prop :=
  ∃ o : Observers, o.sparse.length = k ∧ ∀ {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n),
    ∃ c : Bits → Config Bool, Tiled Generates c ∧ (fixed → Changes Generates c) ∧
      ∀ v, Detects o r (c v) (accepts M i v)

def OnTapes (fixed : Prop) (r : Rule) : Prop := ∃ k, OnTapesAt k fixed r

variable {fixed : Prop} {r : Rule}

theorem OnTapes.weaken {q : Prop} (h : OnTapes fixed r) (imp : q → fixed) :
    OnTapes q r := by
  obtain ⟨k,o,len,p⟩ := h
  refine ⟨k,o,len,fun M i => ?_⟩
  obtain ⟨c,t,b,a⟩ := p M i
  exact ⟨c,t,fun hq => b (imp hq),a⟩

/-- Substituting a generated input also preserves the single reference
plane and the area bound for the alternative bitmap output. -/
theorem serializedAt {n k : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (e : Bits → Bits)
    (gen : Generates e) (ok : ∀ xs, haltingCode xs ↔ accepts M i (e xs))
    (h : OnTapesAt k fixed r) : TheoremLAt k fixed r := by
  obtain ⟨o,len,p⟩ := h
  obtain ⟨c,⟨rs,tiled,rep⟩,finite,obs⟩ := p M i
  refine ⟨o,c ∘ e,len,⟨rs ∘ e,generated_cost (tiled.comp gen),fun xs => rep _⟩,?_,?_⟩
  · intro hfix
    obtain ⟨base,ref,patch,B,count,bg,printer,area⟩ := finite hfix
    obtain ⟨L,short⟩ := (generated_cost gen).output
    refine ⟨base,ref,patch ∘ e,B*(L+1),count,bg,generated_cost (printer.comp gen),fun xs => ?_⟩
    obtain ⟨picture,height,sz⟩ := area (e xs)
    refine ⟨picture,Nat.le_trans height (by rw [Nat.mul_succ]; omega),Nat.le_trans sz ?_⟩
    rw [Nat.mul_assoc,Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (by have := short xs; omega)
  · intro xs
    obtain ⟨grid,sparse,square⟩ := obs (e xs)
    exact ⟨(ok xs).trans grid,(ok xs).trans sparse,(ok xs).trans square⟩

theorem serialized {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n) (e : Bits → Bits)
    (gen : Generates e) (ok : ∀ xs, haltingCode xs ↔ accepts M i (e xs))
    (h : OnTapes fixed r) : TheoremL fixed r := by
  obtain ⟨k,obs⟩ := h
  exact ⟨k,serializedAt M i e gen ok obs⟩

private theorem windowTiles (w : WindowStamp)
    (mode : Occurrence.Sparse.Repeats w ∨ PlanarRows.Exterior w.paint)
    (a : Bits → Words) (read : Readable a) :
    Tiled Generates (fun v => w.paint (a v).read) := by
  let P := ((a []).l+1)*((a []).r+1)
  obtain ⟨d,hp,valid⟩ := Window.layout w mode P (Nat.mul_pos (by omega) (by omega))
  let n := fun v => ((a v).m+5)*w.s.w.toNat*d.p
  have wpos := w.s.hw
  have wn : 0 < w.s.w.toNat := by omega
  have pos (v : Bits) : 0 < n v := Nat.mul_pos (Nat.mul_pos (by omega) wn) hp
  have length : Access (fun v _ => (a v).m) := by
    simpa only [List.length_ofFn] using read.middle.length
  have cut : Access (fun v _ => n v) :=
    ((length.add (.const 5)).mul _).mul _
  refine ⟨fun v => Window.rectangles d (n v) (w.paint (a v).read),
    Window.generates d n cut pos (read.query w),fun v => ⟨Window.count ..,?_⟩⟩
  apply valid
  · rw [read.l]; exact Nat.dvd_mul_right _ _
  · rw [read.r]; exact Nat.dvd_mul_left _ _
  · have h : ((a v).m+5)*w.s.w.toNat ≤ n v :=
      Nat.le_mul_of_pos_right _ hp
    have b := Int.ofNat_le.mpr h
    rwa [Int.natCast_mul, Int.natCast_add, Int.toNat_of_nonneg (by omega)] at b
  · exact Nat.dvd_mul_left _ _

open Compact.Detector.Unrestricted (encoded)
variable {n : Nat} (M : Tag.Machine (Fin n)) (i : Fin n)

private def compactRow (v : Bits) :=
  Compact.CA.Weak.queueWords (Compact.Detector.Loader.inputSeed M i v)

private theorem ofSpatial (a : Bits → Words) (l : ∀ v, (a v).l = (a []).l)
    (r : ∀ v, (a v).r = (a []).r)
    (g : Generates (fun v => (a v).spatial.1) ∧ Generates (fun v => (a v).spatial.2.1) ∧
      Generates (fun v => (a v).spatial.2.2)) : Readable a := by
  refine ⟨?_,g.2.1,g.2.2,l,r⟩
  simpa only [Words.spatial,List.reverse_reverse] using g.1.reverse

private theorem sameLengths (a : Bits → Words) (l r : Bits)
    (ends : ∀ v, (a v).spatial.1 = l ∧ (a v).spatial.2.2 = r) :
    (∀ v, (a v).l = (a []).l) ∧ (∀ v, (a v).r = (a []).r) := by
  have sizes (v : Bits) := And.intro (congrArg List.length (ends v).1)
    (congrArg List.length (ends v).2)
  simp only [Words.spatial,List.length_reverse,List.length_ofFn] at sizes
  constructor <;> intro v <;> have := sizes v <;> have := sizes [] <;> omega

private theorem readable : Readable (compactRow M i) := by
  obtain ⟨l,_,r,_,_,layout⟩ := Compact.CA.Weak.PrintLayout.decomposition
  have last (u : Bits) (live : u ≠ []) :
      (Compact.CA.Weak.queueWords u).spatial.1 = l ∧
      (Compact.CA.Weak.queueWords u).spatial.2.2 = r := by
    cases u with
    | nil => contradiction
    | cons b bs =>
      exact ⟨congrArg Prod.fst (layout b bs),congrArg (fun z => z.2.2) (layout b bs)⟩
  have ends := sameLengths (compactRow M i) l r (fun v =>
    last _ (Compact.Detector.Loader.seed_nonempty M i v))
  exact ofSpatial _ ends.1 ends.2
    (Compact.Detector.Loader.generates_layout M i _ Compact.CA.Weak.PrintLayout.decomposition)

private theorem constantPhase (w : WindowStamp) (outside : PlanarRows.Exterior w.paint) :
    Planar.LinearChanges (fun v => w.paint (compactRow M i v).read) := by
  obtain ⟨B,len⟩ := (generated_cost (readable M i).middle).output
  simp only [List.length_ofFn] at len
  apply Planar.changes w outside (fun v => (compactRow M i v).read) (B+4)
  intro v x out
  apply Compact.Alignment.tails (Compact.Detector.Loader.inputSeed M i v)
    (Compact.Detector.Loader.inputSeed M i [])
  change x ≤ 3 ∨ 4 + ((compactRow M i v).m : Int) ≤ x ∧ 4 + ((compactRow M i []).m : Int) ≤ x
  have h := len v
  have h0 := len []
  simp only [List.length_nil,Nat.zero_add,Nat.mul_one] at h0
  have hh := Int.ofNat_le.mpr h
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hh
  have bb : (B:Int) ≤ (B:Int)*(v.length+1) := by rw [Int.mul_add, Int.mul_one]; exact Int.le_add_of_nonneg_left (Int.mul_nonneg (by omega) (by omega))
  simp only [Int.natCast_add,Int.add_mul] at out
  omega


/-- Direct, reflected and band stamps all consume the identical row.
The fixed-exterior case uses agreement in absolute phase on both tails. -/
private theorem window {k : Nat} (hk : 4 ≤ k ∧ k ≤ 12)
    (u : RowWitness r k fixed) : OnTapesAt k fixed r := by
  obtain ⟨w,t,l,mode,out,ht,len,distinct,⟨N,H,hN,square⟩,obs⟩ := u
  refine ⟨⟨t,l,N,H,ht,distinct,by omega,by omega,hN⟩,len,fun {n} M i => ?_⟩
  let a := compactRow M i
  let c := fun v => w.paint (a v).read
  have read := readable M i
  have tiles : Tiled Generates c := windowTiles w mode a read
  refine ⟨c,tiles,?_,fun v => ?_⟩
  · exact fun f => changePrinter (read.query w) ((Readable.constant (a [])).query w)
      tiles (constantPhase M i w (out f))
  · have source : PlanarSource.Correct (a v).read (accepts M i v) :=
      Compact.Alignment.source M (i,inputTape v)
    have mark : PlanarSource.Display Compact.Detector.Unrestricted.word (a v).read
        (accepts M i v) := Compact.Alignment.display M (i,inputTape v)
    obtain ⟨grid,sparse⟩ := obs _ _ source
    exact ⟨grid,sparse,square _ _ source.sparse mark⟩

/-- On the intrinsic branch the five literal rectangles encode the same
alarm plane as the grid, four probes and filled square. -/
theorem intrinsic_four (h : IntrinsicallyUniversal r.ca) : OnTapesAt 4 fixed r := by
  obtain ⟨w,D,j,k,g,ψ,a,b,H,hw,hD,hg,_,_,_,_,obs⟩ :=
    FourCells.four_filled h (FourCells.vertical_radius r.ca)
  let o : Observers :=
    ⟨FourCells.grid w j k g hg a b,FourCells.stamps D a b,3*D+1,H,
      FourCells.grid_three hw j k g hg a b,FourCells.stamps_distinct hD a b,by simp [FourCells.stamps],
      by simp [FourCells.stamps],by omega⟩
  refine ⟨o,rfl,fun {n} M i => ?_⟩
  let c := alarmPlane w ψ M i
  have tiles : Tiled Generates c := by
    refine ⟨Strip.output w.toNat ψ M i,Strip.printable _ _ _ _ (by omega),fun v => ⟨show 5 ≤ 5 from Nat.le_refl _,?_⟩⟩
    have rep := Strip.partition w.toNat ψ (by omega) (UniversalCheckpoint.initialTape M (i,inputTape v))
    rw [Int.toNat_of_nonneg (Int.le_of_lt hw)] at rep
    exact rep
  refine ⟨c,tiles,?_,fun v => ?_⟩
  · exact fun _ => changePrinter (alarmQuery hw ψ M i .input)
      (alarmQuery hw ψ M i (.fixed [])) tiles (FourCells.input_exterior hw ψ M i)
  · obtain ⟨grid,sparse,square⟩ := obs ⟨n,M,i,inputTape v⟩
    exact ⟨grid.trans (FourCells.grid_iff r _ _ _ _ hg a b _).symm,sparse,square⟩


theorem intrinsic (h : IntrinsicallyUniversal r.ca) : OnTapes fixed r :=
  ⟨4,intrinsic_four h⟩

/-- The same two per-rule witnesses also carry the optional bitmap.
Colour exchange preserves the size of the sparse support. -/
theorem pair_size {m : Nat} (hm : m ∈ allRules) :
    ∃ k, (m,k) ∈ ObserverCounts.sizes ∧
      OnTapesAt k (m ∈ Counts.bandStarts) (Rule.ofNat m) ∧
      OnTapesAt k (m ∈ Counts.bandStarts) (Rule.ofNat m).exch := by
  simp only [allRules,List.mem_append] at hm
  rcases hm with (h|h)|h
  · obtain ⟨a,b⟩ := thirteen_universal_classes m h
    exact ⟨4,List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,h,rfl⟩)),
      intrinsic_four a,intrinsic_four b⟩
  · obtain ⟨k,mem,⟨u⟩⟩ := RowWitness.direct h
    have hk := (ObserverCounts.mem mem).2
    exact ⟨k,mem,window hk u,window hk u.flip⟩
  · have mem : (m,CircuitOccurrence.probeBudget m) ∈ ObserverCounts.sizes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨m,h,rfl⟩)
    obtain ⟨u⟩ := RowWitness.circuit (fixed := m ∈ Counts.bandStarts) h
    have hk := (ObserverCounts.mem mem).2
    exact ⟨_,mem,window hk u,window hk u.flip⟩

theorem pair {m : Nat} (hm : m ∈ allRules) :
    OnTapes (m ∈ Counts.bandStarts) (Rule.ofNat m) ∧
    OnTapes (m ∈ Counts.bandStarts) (Rule.ofNat m).exch := by
  obtain ⟨k,_,a,b⟩ := pair_size hm
  exact ⟨⟨k,a⟩,⟨k,b⟩⟩

end CA.Weak.Literal
