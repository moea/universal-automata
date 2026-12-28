import Probe
import Rule54Lean.PortCoast
import Rule54Lean.Store

/-! Interior times of a flight, including the border of each collision.
The time coordinate counts grouped ticks. -/
namespace Detector
open Rule54 Rule54Lean Encounters Manifest WriterGrid
open Rule54Lean.Track (overlay solo)

theorem idle_gap {s : Sites} (g : Grid.Parked s) : quiet (Grid.row s) 4096 := by
  intro j x lo hi
  have := g.width j
  apply Grid.clearGap s g j x <;> simp only [origin,Grid.origin,Grid.P] at * <;> omega

theorem quiet_at {s : Sites} (g : Grid.Parked s) {a : Int} {w : Word} (j : Int)
    (lo : origin j-40010 ≤ a) (hi : a+w.length ≤ origin j+40010) :
    quiet (overlay (solo a w) (Grid.row s)) 40010 := by
  intro k x l r
  have bg := idle_gap g k x (by omega) (by omega)
  unfold overlay
  split
  · exact bg
  · rename_i bad
    have := Track.solo_nonether _ _ _ bad
    simp only [origin,Layout.P] at lo hi l r
    omega

theorem overlay_eq {x : BRow} {a : Int} {w : Word}
    (bg : ∀ i, a ≤ i → i < a + w.length → x i = 13) :
    overlay (solo a w) x = fly x a w := by
  funext i
  by_cases h : a ≤ i ∧ i < a+w.length
  · simp only [overlay, solo, paint, fly, if_pos h, bg _ h.1 h.2]
    split <;> simp_all
  · simp [overlay,solo,paint,fly,h]

/-- Use Euclidean division to locate a digit in the open corridor.
An empty endpoint may be traversed as well. -/
private theorem gap {s : Sites} (g : Grid.Parked s) (i j x : Int) (_ord : i < j)
    (empty : ∀ k, i < k → k < j → s k = [])
    (lo : origin i-200000 ≤ x) (hi : x ≤ origin j+200000)
    (l : s i=[] ∨ origin i + (s i).length ≤ x)
    (r : s j=[] ∨ x < origin j) : Grid.row s x = 13 := by
  let k := x / Layout.P
  have pos : origin k ≤ x ∧ x < origin (k+1) := by
    simp only [k,origin,Layout.P]; omega
  have width := g.width k
  apply Grid.clearGap s g k x _ pos.2
  change origin k + _ ≤ x
  by_cases eq : k=i
  · rw [eq] at pos ⊢; rcases l with h | h
    · rw [h]; simp only [List.length_nil,Int.natCast_zero]; omega
    · exact h
  by_cases eq' : k=j
  · rw [eq'] at pos ⊢; rcases r with h | h
    · rw [h]; simp only [List.length_nil,Int.natCast_zero]; omega
    · omega
  by_cases mid : i < k ∧ k < j
  · rw [empty k mid.1 mid.2]; simp; omega
  simp only [origin,Layout.P] at pos lo hi ⊢
  omega

inductive Travel (X : Nat → BRow) (s : Sites) (i j : Int) (w : Word) (t n : Nat) : Prop where
  | east (h : i < j)
      (along : ∀ d ≤ n, ∃ a, X (t+d) = fly (Grid.row s) a w)
  | west (h : j < i) (a : Int)
      (lo : origin i - 200000 ≤ a) (hi : a ≤ origin i + 200000)
      (dest : origin j ≤ a - n ∧ a - n ≤ origin j + 40005)
      (along : ∀ d ≤ n, X (t+d) = fly (Grid.row s) (a-d) w)
  | idle (ne : w ≠ B 1250) (along : ∀ d ≤ n, X (t+d) = Grid.row s)

def History (X : Nat → BRow) :=
  ∀ t d, X (t+d) = HashLife.evolve H d (X t)

theorem coast_all {X : Nat → BRow} (hist : History X) {t : Nat} {s : Sites} (g : Grid.Parked s)
    (i j : Int) (p r : Port) (o v : Nat) (before outDir inDir after : Bool)
    (hp : Flight p o before outDir) (hr : Flight r v inDir after)
    (pr : p.room) (rr : r.room) (ho : o≤5) (hv : v≤5)
    (depart : s i=ParkedPart.stored o p.parked) (arrive : s j=pad v r.before)
    (wave : p.exitWave=r.enter) (order : forward inDir i j)
    (inner : ∀ k, min i j<k → k<max i j → s k=[])
    (start : X t = overlay (solo (origin i+o+p.exitAt) p.exitWave) (Grid.row s)) :
    Travel X s i j r.enter t (flightTime inDir i j p r o v) := by
  have src := (flight_ranges p o pr ho).2
  have dst := (flight_ranges r v rr hv).1
  have input := hr.enterClear
  have output := hp.exitClear
  have motion := hp.outgoing
  rw [←wave] at dst ⊢
  by_cases same : outDir = inDir
  · subst outDir
    let a := origin i+o+p.exitAt
    let b := origin j+v+r.enterAt
    let n := flightTime inDir i j p r o v
    have src' : origin i-199998 ≤ a ∧ a+p.exitWave.length ≤ origin i+199998 := by
      dsimp [a]; omega
    have dst' : origin j-199998 ≤ b ∧ b+p.exitWave.length ≤ origin j+199998 := by
      dsimp [b]; omega
    change Travel X s i j p.exitWave t n
    cases inDir with
    | false =>
      change j<i at order
      have dist : a-(n:Int)=b := by
        simp only [a,b,n,flightTime,Grid.westTime,Bool.false_eq_true,ite_false,
          Grid.origin,Grid.P,origin,Layout.P] at *
        omega
      change ((pad v r.before).length:Int) ≤ (v:Int)+r.enterAt-1 at input
      rw [←arrive] at input
      change ParkedPart.stored o p.parked=[] ∨ (o:Int)+p.exitAt+(p.exitWave.length:Int)+1<0 at output
      -- The entering word ends within 40000 digits, with displacement at most five.
      have tight := rr.2.2.1
      refine Travel.west order a (by omega) (by omega) (by dsimp [b] at *; omega) ?_
      intro d hd
      have bg : ∀ x, a-(d:Int)-1 ≤ x → x ≤ a+(p.exitWave.length:Int)+1 → Grid.row s x=13 := by
        intro x l h
        apply gap g j i x order (fun k l h => inner k (by omega) (by omega)) (by omega) (by omega)
        · right; dsimp [b] at dist; omega
        · rcases output with e | e
          · exact Or.inl (depart.trans e)
          · right; dsimp [a] at h; omega
      rw [hist,start,Grid.west_coast s g a _ d motion bg]
      exact overlay_eq (fun x l h => bg x (by omega) (by omega))
    | true =>
      change i<j at order
      have dist : a+(n:Int)=b := by
        simp only [a,b,n,flightTime,Grid.eastTime,ite_true,Grid.origin,Grid.P,origin,Layout.P] at *
        omega
      change (v:Int)+r.enterAt+(r.enter.length:Int)<0 at input
      rw [←wave] at input
      change ParkedPart.stored o p.parked=[] ∨
        ((ParkedPart.stored o p.parked).length:Int)≤(o:Int)+p.exitAt-2 at output
      rw [←depart] at output
      refine Travel.east order ?_
      intro d hd
      have bg : ∀ x, a-2 ≤ x → x ≤ a+(d:Int)+(p.exitWave.length:Int) → Grid.row s x=13 := by
        intro x l h
        apply gap g i j x order (fun k l h => inner k (by omega) (by omega)) (by omega) (by omega)
        · rcases output with h | h
          · exact Or.inl h
          · right; dsimp [a] at l; omega
        · right; dsimp [b] at dist; omega
      refine ⟨a+d,?_⟩
      rw [hist,start,Grid.east_coast s g a _ d motion bg]
      exact overlay_eq (fun x l h => bg x (by omega) (by omega))
  · have motion' := hr.incoming
    rw [←wave] at motion'
    have idle : ∀ z, solo z p.exitWave=fun _ => 13 := by
      cases outDir <;> cases inDir <;> first
        | contradiction
        | exact two_directions_ether _ motion motion'
        | exact two_directions_ether _ motion' motion
    refine Travel.idle ?_ ?_
    · intro he
      have he' := congrFun (idle 0) 0
      rw [he] at he'
      obtain ⟨len,first,_⟩ := train_shape 1249
      change (B 1250).length = 9997 at len
      have v : solo 0 (B 1250) 0 = 1 := by
        change (B 1250)[0]? = some 1 at first
        rw [solo,paint,if_pos (by omega)]
        exact congrArg (fun z : Option Nibble => z.getD 13) first
      rw [v] at he'
      exact absurd he' (show (1:Nibble) ≠ 13 by decide)
    · intro d _
      have e : X t = Grid.row s := by rw [start,idle]; funext x; simp [overlay]
      rw [hist,e]
      exact Splicing.fixed_evolve H (Grid.row s) (Grid.idle s g) _
end Detector
