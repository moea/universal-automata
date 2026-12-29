import InputWidth
import Patch

/-! Common geometry of the two encoders. A lane of incoming packets
    uses just two values of x+y. Terminal replacement and translation
    preserve that count and add only a constant to the radius. -/
namespace CA.RadiusLower
open Gate Gate.Node Rule54Lean SourceMachine
open AnyTick (aim patch localView)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def tracks (a : Point) := [a.1+a.2-1,a.1+a.2+1]

theorem packet_tracks (a p : Point) (d : Int)
    (h : p ∈ pose (alongLine a .Y d) .Y H) : p.1+p.2 ∈ tracks a := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have hw : ∀ z ∈ H, z.1-z.2 = -1 ∨ z.1-z.2 = 1 := by decide
  have := hw _ hv
  simp only [tracks,List.mem_cons,List.not_mem_nil,or_false,alongLine,Frame.act]
  omega

theorem off_lines {E : Tape → Sites} {lines : List Int} (fixed : Sites)
    (data : Tape → Sites) (eq : ∀ t, E t = fixed ++ data t)
    (within : ∀ t p, p ∈ data t → p.1+p.2 ∈ lines) : OnLines E lines := by
  intro t u x y out
  have miss (v : Tape) : (x,y) ∉ data v := fun h => out (within _ _ h)
  simp [draw,eq,miss]

/-- Linear support with at most k variable diagonal coordinates. -/
def Linear (E : Tape → Sites) (k : Nat) : Prop :=
  (∃ lines, lines.length ≤ k ∧ OnLines E lines) ∧
  ∃ a b, ∀ t, Fits (E t) (a+b*size t)

theorem patched {E E' : Tape → Sites} {k : Nat} (old : Linear E k)
    (eq : ∀ t, draw (E' t) =
      shift (-aim.1) (-aim.2) (patch 0 (localView (draw (E t))))) :
    Linear E' k := by
  obtain ⟨⟨lines,le,agrees⟩,a,b,small⟩ := old
  constructor
  · let d := aim.1+aim.2+observeOrigin.1+observeOrigin.2
    refine ⟨lines.map (·-d), by rwa [List.length_map], ?_⟩
    intro t u x y outside
    rw [eq,eq,shift,shift,patch,patch]
    split
    · rfl
    rw [localView,localView,shift,shift]
    apply agrees
    intro inside
    exact outside (List.mem_map.mpr ⟨_,inside,by unfold d; omega⟩)
  · refine ⟨a+204,b,?_⟩
    intro t x y far
    rw [eq,shift,patch]
    split
    · rename_i h
      have smallWindow := h.1
      simp [Close,aim] at smallWindow
      unfold dist at far
      omega
    rw [localView,shift]
    apply small
    simp [dist,aim,observeOrigin] at far ⊢
    omega

/-- A launch in slot k requires a live site at least kQ from the
    origin. Its first cell survives replacing and translating the terminal. -/
theorem witness {s s' : Sites} {a : Point} {k : Nat} (left : a.1 ≤ -512)
    (packet : ∀ p ∈ pose (alongLine a .Y (-16-(k:Int)*Fabric.Q)) .Y H, p ∈ s)
    (eq : draw s' = shift (-aim.1) (-aim.2) (patch 0 (localView (draw s)))) :
    ∀ r, Fits s r ∨ Fits s' r → k*2^176 ≤ r := by
  let d : Int := 16+(k:Int)*Fabric.Q
  let x := a.1-d
  let y := a.2+d-1
  have on : draw s x y = true := by
    rw [draw,decide_eq_true_eq]
    apply packet
    refine List.mem_map.mpr ⟨(0,1),by decide,?_⟩
    simp only [alongLine,Frame.act,Prod.mk.injEq,x,y,d]
    omega
  have far : x ≤ -512-((k*2^176:Nat):Int) := by
    simp only [x,d,Fabric.Q,Int.natCast_mul,Int.natCast_pow]
    omega
  intro r fit
  apply Nat.le_of_not_lt
  intro short
  rcases fit with old|new
  · have hit := old x y (by unfold dist; omega)
    simp [on] at hit
  let u := x-observeOrigin.1-aim.1
  let v := y-observeOrigin.2-aim.2
  have hit := new u v (by simp [dist,u,aim,observeOrigin]; omega)
  rw [eq,shift,patch,if_neg] at hit
  · rw [localView,shift,show u - -aim.1 - -observeOrigin.1 = x by unfold u; omega,
      show v - -aim.2 - -observeOrigin.2 = y by unfold v; omega,on] at hit
    contradiction
  · intro inside
    have h := inside.1
    simp [Close,u,observeOrigin] at h
    omega

theorem width_linear {N : Nat} (M : Tag.Machine (Fin N)) (q : Fin N) (t : Tape) :
    (Stream15.input M (q,t)).row.length ≤ bound M 0 + 48*size t := by
  have h := input_width M q t
  unfold bound at *
  omega

#print axioms patched
end CA.RadiusLower
