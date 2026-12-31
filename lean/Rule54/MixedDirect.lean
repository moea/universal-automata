import DirectOccurrence
import CircuitOccurrence
import LowerBound

/-! Transfer finite Rule 54 queries through vertically repeated one-tick codes.
The probes follow one letter of a template under every translation. This
letter is the current bit, the next bit or a constant. A mixed match rules
out a constant. With no constant letters even single-colour queries work.
These layouts are independent of the choices of cuts for the bitmap count. -/
namespace CA.Weak.MixedDirect
open Staggered CircuitOccurrence Occurrence

/-- Column type zero uses height zero. In the two-column layouts the
other column uses half the vertical period. -/
def levelAt (w h : Nat) (i : Int) : Int := (i % w) * ↑(h / 2)

def probes (w h : Nat) (flip : Bool) (l : List (Int × Bool)) : List (Int × Int × Bool) :=
  l.map fun p => (p.1, levelAt w h p.1, flip ^^ p.2)

/-- One stamp and one choice of probe positions serve all rows and all
queries. The flag `every` allows monochromatic queries as well. -/
def Transfers (every : Bool) (r : Rule) : Prop :=
  ∃ (s : Stamp) (w h : Nat) (flip : Bool), (w = 1 ∨ w = 2) ∧ 0 < h ∧
    (∀ a x y, s.paint a x (y+h) = s.paint a x y) ∧
    ∀ l : List (Int × Bool), (every = true ∨ Mixed l) → (l.map Prod.fst).Nodup →
      (probes w h flip l).length = l.length ∧
      ((probes w h flip l).map fun p => (p.1,p.2.1)).Nodup ∧
      ∀ a, Occurs l a ↔ PlaneOccurs (probes w h flip l) r (s.paint a)

private theorem distinct (w h : Nat) (flip : Bool) (l : List (Int × Bool))
    (unique : (l.map Prod.fst).Nodup) :
    ((probes w h flip l).map fun p => (p.1,p.2.1)).Nodup := by
  simp only [probes,List.map_map,List.Nodup,List.pairwise_map] at unique ⊢
  exact unique.imp fun neq e => neq (congrArg (@Prod.fst Int Int) e)

theorem Transfers.exchange {every : Bool} {r : Rule} (t : Transfers every r) :
    Transfers every r.exch := by
  obtain ⟨s,w,h,f,hw,hh,per,hit⟩ := t
  have eq (a) : s.flip.paint a = neg (s.paint a) := rfl
  refine ⟨s.flip,w,h,!f,hw,hh,fun a x y => congrArg Bool.not (per a x y),?_⟩
  intro l mixed unique
  refine ⟨List.length_map _,distinct w h _ l unique,fun a => ?_⟩
  have flip (b c d : Bool) : (!b) = ((!c) ^^ d) ↔ b = (c ^^ d) := by
    cases b <;> cases c <;> cases d <;> decide
  simpa only [PlaneOccurs,probes,List.forall_mem_map,eq,Rule.iter_exch,neg,flip] using
    (hit l mixed unique).2.2 a

/-- A common letter on all probe columns, tested on one period. -/
private def Reads (s : Staggered.Code) (p : Bool) (x y : Int) (f : Bool → Bool → Bool) : Prop :=
  ∀ i ∈ List.range s.w, ∀ l a b : Bool,
    pixel s p (x+i) (y+levelAt s.w s.h i) l a b = f a b

private instance (s p x y f) : Decidable (Reads s p x y f) := by unfold Reads; infer_instance

private def Aligned (every : Bool) (s : Staggered.Code) : Prop :=
  (s.w = 1 ∨ s.w = 2) ∧
  ∀ p : Bool, ∀ x ∈ List.range s.w,
    (∃ y ∈ List.range s.h, Reads s p x y (fun a _ => a)) ∧
    ∀ y ∈ List.range s.h,
      Reads s p x y (fun a _ => a) ∨ Reads s p x y (fun _ b => b) ∨
        (every = false ∧ ∃ c : Bool, Reads s p x y (fun _ _ => c))

private instance (every s) : Decidable (Aligned every s) := by unfold Aligned; infer_instance

/-- The directory uses a paired code for Wolfram 604 (Lean 398).
For unrestricted queries we also check its one-tick checkerboard. -/
private def checker : Staggered.Code :=
  ⟨2,2,false,[[0,204],[204,0]],[[204,0],[0,204]]⟩

private def candidates := (398,checker) :: (translated ++ cert)

/-- The truth-table bytes 204 and 170 project onto the central and
right bits. In the mixed case we also admit the two constant tables.
This filter only proposes candidates for the alignment proof. -/
private def select (every : Bool) (s : Staggered.Code) : Bool :=
  s.w ≤ 2 && (s.even ++ s.odd).all fun col =>
    col.all fun b => b == 204 || b == 170 || (!every && (b == 0 || b == 255))

def hosts (every : Bool) : List Nat :=
  (candidates.filter fun z => select every z.2).map Prod.fst

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem simulation : ∀ z ∈ candidates, good z.2 z.1 := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|mem
  · decide +kernel
  rcases List.mem_append.mp mem with ht|hc
  · exact all_good z ht
  · exact Staggered.valid z hc

private def columns := (candidates.map Prod.snd).eraseDups
private theorem coverage : ∀ z ∈ candidates, z.2 ∈ columns := by decide +kernel

private theorem alignments : ∀ every : Bool, ∀ s ∈ columns,
    select every s = true → Aligned every s := by decide +kernel

theorem subsets :
    (∀ n ∈ hosts true, n ∈ hosts false) ∧ (∀ n ∈ hosts false, n ∈ extra) := by decide +kernel

end

variable {s : Staggered.Code} {every : Bool} {n : Nat}

/-- Reduce arbitrary signed origins and offsets to the three residues
in the finite test. The horizontal coordinate is unchanged. -/
private theorem Reads.line {p : Bool} {x y X Y : Int} {f : Bool → Bool → Bool}
    (h : Reads s p x y f) (hw : 0 < s.w) (hx : x % s.w = X % s.w)
    (hy : y % s.h = Y % s.h) (a : Rule54.Row) (i : Int) :
    paint s p a (X+i) (Y+levelAt s.w s.h i) = f (a (X+i)) (a (X+i+1)) := by
  obtain ⟨hi,ei⟩ := View.reduce i hw
  have e := h _ hi (a (X+i-1)) (a (X+i)) (a (X+i+1))
  have ex : (x+↑(i % s.w).toNat) % s.w = (X+i) % s.w := by
    rw [ei,Int.add_emod,Int.emod_emod,hx,← Int.add_emod]
  have ey : (y+levelAt s.w s.h ↑(i % s.w).toNat) % s.h =
      (Y+levelAt s.w s.h i) % s.h := by
    rw [ei,levelAt,Int.emod_emod,Int.add_emod,hy,← Int.add_emod]; rfl
  simp only [pixel,ex,ey] at e
  exact e

private theorem queries (g : good s n) (ok : Aligned every s)
    (l : List (Int × Bool)) (eligible : every = true ∨ Mixed l) (a : Rule54.Row) :
    Occurs l a ↔ PlaneOccurs (probes s.w s.h false l) (Rule.ofNat n) (paint s false a) := by
  have run (k : Nat) : iter (Rule.ofNat n).ca.step k (paint s false a) =
      paint s (k%2 == 1) (Rule54.steps k a) := by
    simpa only [single,Nat.one_mul] using
      View.rounds_of_advance (v:=single s) (r:=Rule.ofNat n) (E:=paint s) (step g) a k
  simp only [Occurs,PlaneOccurs,probes,List.forall_mem_map,run,Bool.false_xor]
  constructor
  · rintro ⟨k,X,hit⟩
    obtain ⟨hx,ex⟩ := View.reduce X g.1
    obtain ⟨y,_,read⟩ := (ok.2 (k%2 == 1) _ hx).1
    refine ⟨k,X,y,fun q hq => ?_⟩
    exact (read.line g.1 (by rw [ex,Int.emod_emod]) rfl _ _).trans (hit q hq)
  · rintro ⟨k,X,Y,hit⟩
    obtain ⟨hx,ex⟩ := View.reduce X g.1
    obtain ⟨hy,ey⟩ := View.reduce Y g.2.1
    let row := Rule54.steps k a
    have recover (f : Bool → Bool → Bool)
        (h : Reads s (k%2 == 1) ↑(X%s.w).toNat ↑(Y%s.h).toNat f) (q : Int × Bool)
        (hq : q ∈ l) : f (row (X+q.1)) (row (X+q.1+1)) = q.2 :=
      (h.line g.1 (X:=X) (Y:=Y) (by rw [ex,Int.emod_emod])
        (by rw [ey,Int.emod_emod]) row q.1).symm.trans (hit q hq)
    rcases (ok.2 (k%2 == 1) _ hx).2 _ hy with left | right | ⟨off,c,constant⟩
    · exact ⟨k,X,recover _ left⟩
    · refine ⟨k,X+1,fun q hq => ?_⟩
      rw [show X+1+q.1 = X+q.1+1 by omega]
      exact recover _ right q hq
    · obtain ⟨i,j,hi,hj⟩ := eligible.resolve_left (by simp [off])
      have h₀ : c = false := recover _ constant _ hi
      have h₁ : c = true := recover _ constant _ hj
      exact Bool.false_ne_true (h₀.symm.trans h₁) |>.elim

private theorem transfer (g : good s n) (ok : Aligned every s) :
    Transfers every (Rule.ofNat n) := by
  obtain ⟨stamp,_,eq,_⟩ := realizes g
  refine ⟨stamp,s.w,s.h,false,ok.1,g.2.1,?_,?_⟩
  · intro a x y
    simp only [eq,paint,pixel,Int.add_emod_right]
  · intro l mixed unique
    exact ⟨List.length_map _,distinct _ _ _ l unique,fun a => by
      rw [eq]; exact queries g ok l mixed a⟩

private theorem pair (hn : n ∈ hosts every) :
    Transfers every (Rule.ofNat n) ∧ Transfers every (Rule.ofNat n).exch := by
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp hn
  obtain ⟨mem,pass⟩ := List.mem_filter.mp h
  have t := transfer (simulation z mem) (alignments every z.2 (coverage z mem) pass)
  exact ⟨t,t.exchange⟩

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every mixed finite query, without guards. -/
theorem mixed_bound : BoundFor (Transfers false) (hosts false) 236 470 := by
  apply BoundFor.sublist _ _ (fun _ h => pair h)
  · exact fun n hn => by simp [allRules,subsets.2 n hn]
  · decide +kernel

/-- The constant-free subfamily also transfers every monochromatic query. -/
theorem all_bound : BoundFor (Transfers true) (hosts true) 88 176 := by
  apply BoundFor.sublist _ _ (fun _ h => pair h)
  · exact fun n hn => by simp [allRules,subsets.2 n (subsets.1 n hn)]
  · decide +kernel

end
end CA.Weak.MixedDirect
