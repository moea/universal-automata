import HRoute
namespace CA.HRoute
open Op
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def translate (x y t : Int) (p : Port) : Port :=
  ⟨x+p.x,y+p.y,t+p.t,p.e,p.f⟩

theorem advance_translate (x y t : Int) (p : Port) (op : Op) :
    advance (translate x y t p) op = translate x y t (advance p op) := by
  cases op <;> simp [advance,translate,go] <;> omega

theorem run_translate (x y t : Int) (p : Port) (w : Path) :
    run (translate x y t p) w = translate x y t (run p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons op w ih =>
    rw [run,advance_translate,ih,run]

theorem run_from (x y t : Int) (w : Path) :
    run ⟨x,y,t,.E,.N⟩ w = translate x y t (run initial w) := by
  simpa [translate,initial] using run_translate x y t initial w

def block (r : Int) : Path := [fly 128] ++ pair r 220 r ++ [fly 128]

theorem block_run (r : Int) : run initial (block r) =
    ⟨512,0,512+60+2*r,.E,.N⟩ := by
  simp [block,pair,J,initial,run,advance,go,Axis.rev,Axis.dx,Axis.dy]; omega

theorem block_valid (host : Nat) (r : Int) (hr : 128 ≤ r) :
    Valid host false (block r) := by
  simp [block,pair,J,Valid]; omega

/-- A list of R ordinary blocks. The final parameter is the sum of the chosen lengths. -/
inductive Bank (bound : Int) : Nat → Path → Int → Prop
  | nil : Bank bound 0 [] 0
  | cons {n : Nat} {w : Path} {d : Int} (r : Int) (lo : 128 ≤ r) (hi : r ≤ bound)
      (rest : Bank bound n w d) : Bank bound (n+1) (block r ++ w) (r+d)

theorem bank_total {n : Nat} {w : Path} {d bound : Int} (h : Bank bound n w d) :
    run initial w = ⟨512*n,0,572*n+2*d,.E,.N⟩ := by
  induction h with
  | nil => simp [run,initial]
  | cons r lo hi rest ih =>
    rw [run_append,block_run,run_from,ih]
    simp [translate]; omega

theorem bank_valid {n : Nat} {w : Path} {d bound : Int} (host : Nat)
    (h : Bank bound n w d) : Valid host false w := by
  induction h with
  | nil => rfl
  | cons r lo hi rest ih => exact valid_append (block_valid host r lo) ih

theorem bank_exists (n : Nat) (d bound : Int) (hb : 128 ≤ bound)
    (lo : 128*n ≤ d) (hi : d ≤ bound*n) : ∃ w, Bank bound n w d := by
  induction n generalizing d with
  | zero =>
    simp at lo hi
    have : d=0 := by omega
    subst d; exact ⟨[], .nil⟩
  | succ n ih =>
    simp [Int.mul_add] at lo hi
    let r := max 128 (d-bound*n)
    have a : 128 ≤ r := by unfold r; omega
    have b : r ≤ bound := by unfold r; omega
    have hbn : 128*(n:Int) ≤ bound*n := Int.mul_le_mul_of_nonneg_right hb (by omega)
    obtain ⟨w,hw⟩ := ih (d-r) (by unfold r; omega) (by unfold r; omega)
    exact ⟨_, by simpa only [show r+(d-r)=d by omega] using Bank.cons r a b hw⟩

def parity (D : Int) : Int := if D%2=0 then 512 else 511

theorem packed (host : Nat) (hr : host=453 ∨ host=461) (R : Nat) (D : Int)
    (hR : 64 ≤ R) (low : 511 + 316*(R:Int) ≤ D)
    (high : D ≤ 512 + 60*(R:Int) + 4*((R:Int)*R)) :
    ∃ w d, Bank (2*R) R w d ∧
      Valid host false (delay host 512 0 (parity D) ++ w) ∧
      run initial (delay host 512 0 (parity D) ++ w) =
        ⟨512*((R:Int)+1),0,512*((R:Int)+1)+D,.E,.N⟩ := by
  let t := (D-parity D-60*(R:Int))/2
  have fit : Fits host 512 0 (parity D) := by
    unfold parity
    split <;> constructor <;> intros <;> omega
  have eq : D=parity D+60*(R:Int)+2*t := by unfold t parity; split <;> omega
  have lo : 128*(R:Int) ≤ t := by unfold t parity; split <;> omega
  have hi : t ≤ 2*(R:Int)*R := by
    rw [Int.mul_assoc]
    unfold t parity; split <;> omega
  obtain ⟨w,h⟩ := bank_exists R t (2*R) (by omega) lo hi
  refine ⟨w,t,h,valid_append (delay_valid fit) (bank_valid host h),?_⟩
  rw [run_append,delay_result fit,run_from,bank_total h]
  simp [translate]; omega
end CA.HRoute
