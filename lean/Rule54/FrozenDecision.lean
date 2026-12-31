import FrozenAutomaton
import GridAutomaton

/-! All sites read one grid anchor and one time, but may have different
arrival times. The product chooses one distance digit per pattern entry. -/
namespace CA.Frozen
open FiniteOrbit GridCarry Weak.Rectangles

private def Matches (R p n : Nat) (ss : List Site) (x y : Int) (t : Nat) :=
  ∀ s ∈ ss, Holds R p n s x y t

private def next (R p n : Nat) (i j : Int) (k : Nat) : List Site → List (List Site)
  | [] => [[]]
  | s::ss => Affine.pairs List.cons [advance R p n s i j k 0,advance R p n s i j k 1]
      (next R p n i j k ss)

private theorem step {R p : Nat} (pos : 0 < R) (hp : 0 < p) (n : Nat)
    (ss : List Site) {i j : Int} {k : Nat} (i0 : 0 ≤ i) (i1 : i ≤ 1)
    (j0 : 0 ≤ j) (j1 : j ≤ 1) (hk : k ≤ 1) (x y : Int) (t : Nat) :
    (∃ us ∈ next R p n i j k ss, Matches R p n us x y t) ↔
    Matches R p n ss (2*x+i) (2*y+j) (2*t+k) := by
  induction ss with
  | nil => simp [Matches,next]
  | cons s ss ih =>
    have a := advance_iff pos hp n s i0 i1 j0 j1 hk x y t
    change _ ↔ (∀ u ∈ s::ss, _)
    rw [List.forall_mem_cons,←a,←show (∃ us ∈ next R p n i j k ss, Matches R p n us x y t)
        ↔ ∀ z ∈ ss, Holds R p n z (2*x+i) (2*y+j) (2*t+k) from ih]
    constructor
    · rintro ⟨us,m,ok⟩
      rw [next,Affine.pairs] at m
      obtain ⟨b,hb,w⟩ := List.mem_flatMap.mp m
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp w
      obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
      refine ⟨?_,v,hv,tail⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact .inl first
      · rw [List.mem_singleton.mp hb] at first
        exact .inr first
    · rintro ⟨b,v,hv,tail⟩
      rw [next]
      rcases b with u|u
      · exact ⟨_,Affine.mem_pairs _ (List.mem_cons_self) hv,List.forall_mem_cons.mpr ⟨u,tail⟩⟩
      · exact ⟨_,Affine.mem_pairs _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hv,
          List.forall_mem_cons.mpr ⟨u,tail⟩⟩

private def Valid (R p m : Nat) (ss : List Site) :=
  ss.length = m ∧ ∀ s ∈ ss, Good R p s

private theorem arity (R p n : Nat) (i j : Int) (k : Nat) (ss : List Site) :
    (next R p n i j k ss).length = 2^ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp [next,Affine.pairs_length,ih,Nat.pow_succ,Nat.mul_comm]

private theorem valid_next {R p m : Nat} {ss : List Site} (valid : Valid R p m ss)
    (n : Nat) (i j : Int) (k : Nat) :
    ∀ us ∈ next R p n i j k ss, Valid R p m us := by
  obtain ⟨rfl,good⟩ := valid
  induction ss with
  | nil => simp [next,Valid]
  | cons s ss ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp good
    intro us hu
    rw [next,Affine.pairs] at hu
    obtain ⟨b,hb,w⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp w
    obtain ⟨len,rest⟩ := ih tail v hv
    refine ⟨by simp [len],List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact advance_good first n i j k 0
    · rw [List.mem_singleton.mp hb]
      exact advance_good first n i j k 1

def search (r p n : Nat) (c : Config Bool) (g : Grid) (h : Pattern) :=
  let R := width (r+1) h + 1
  acceptsNFA ((stateBound R p)^h.length) (2^h.length)
    (fun ss i j k => next R p n i j k ss)
    (fun ss x y t => ss.all fun s => finish R p n s x y t)
    (h.map (initial R p c)) g

theorem search_iff {r p n : Nat} {c : Config Bool} (hn : n ∈ rules) (hp : 0 < p)
    (hc : Affine.Tame r p c) (g : Grid) (h : Pattern) :
    search r p n c g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  let R := width (r+1) h + 1
  have pos : 0 < R := Nat.succ_pos _
  obtain ⟨pool,len,cover⟩ := finite_states R p
  have cert := acceptsNFA_iff ((stateBound R p)^h.length) (2^h.length)
    (fun ss i j k => next R p n i j k ss)
    (fun ss x y t => ss.all fun s => finish R p n s x y t)
    (h.map (initial R p c)) g (Matches R p n) (Valid R p h.length) (Affine.words pool h.length)
    (by simp only [Affine.words_length,len,Nat.le_refl])
    (fun ss hs => Affine.mem_words hs.1 (fun s m => cover _ (hs.2 s m)))
    (fun ss hs i j k => by simp only [arity,hs.1,Nat.le_refl])
    (fun _ valid i j k _ _ _ _ _ => valid_next valid n i j k)
    (by simp only [Valid,List.length_map,List.forall_mem_map,initial_good,implies_true,and_self])
    (fun ss _ x y t => by simp [Matches,List.all_eq_true,finish_iff pos hp])
    (fun ss _ _ _ _ => step pos hp n ss)
  rw [search]
  refine cert.trans ?_
  simp only [Occurs,Matches,List.forall_mem_map]
  refine exists_congr fun t => exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
  exact forall_congr' fun _ => forall_congr' fun ha => initial_iff hn hp hc ha x y t

def checkRectangles (n : Nat) (rs : List Rectangle) (g : Grid) (h : Pattern) : Bool :=
  search (Affine.radius rs) (Affine.period rs) n (Affine.read rs) g h

theorem rectangles_iff {n : Nat} (hn : n ∈ rules) {rs : List Rectangle} {c : Config Bool}
    (hc : Represents rs c) (g : Grid) (h : Pattern) :
    checkRectangles n rs g h = true ↔ Occurs (Rule.ofNat n) c g h := by
  rw [checkRectangles,search_iff hn (Affine.period_pos rs) (Affine.read_tame hc),Affine.read_eq hc]

#print axioms rectangles_iff
end CA.Frozen

namespace CA.Frozen.Examples
open GridCarry Weak.Rectangles

private def board : Rectangle := ⟨none,none,none,none,⟨2,2,[[false,true],[true,false]]⟩⟩
private def seam : List Rectangle :=
  [⟨none,some 0,none,none,⟨1,1,[[false]]⟩⟩,{ board with left := some 0 }]

-- With no equal pair the rules disagree at odd times.
#guard checkRectangles 4000 [board] ⟨⟨-1,1,1⟩,[]⟩ [(0,0,true)]
#guard checkRectangles 95 [board] ⟨⟨-1,1,1⟩,[]⟩ [(0,0,false)]

-- Distance two from an equal pair, at time three.
#guard checkRectangles 95 seam ⟨⟨1,1,3⟩,[]⟩ [(0,0,true)]

-- A negative coefficient selects a positive odd time. At the seam
-- the origin already has an equal neighbour.
#guard checkRectangles 95 seam ⟨⟨0,0,-1⟩,[⟨0,0,-2⟩]⟩ [(0,0,true)]
#guard !checkRectangles 95 seam ⟨⟨0,0,-1⟩,[]⟩ []

end CA.Frozen.Examples
