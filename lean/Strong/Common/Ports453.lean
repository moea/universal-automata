import Plane453

/- Exact complete-plane transitions. Positions in the formulas are shifted
by (20,20) physical cells before row-major packing. -/
namespace CA.Echo453
open CA.Sparse453

def pixels (xs : List Nat) := xs.foldl (fun s i => s ||| (1 <<< i)) 0
def top : Nat := pixels [976, 937, 1017, 898, 978, 859, 939]
def bottom : Nat := pixels [742, 822, 703, 783, 664, 744, 705]
def mark : Nat := pixels [820, 861]
def probe : Nat := pixels [1056, 1017, 1097, 978, 1058, 939, 1019]
def through : Nat := pixels [783, 744, 824, 705, 785, 666, 746]
def flash : Nat := pixels [410, 451, 574, 615, 738, 779, 902, 943, 1066, 1107, 1230, 1271]
def after : Nat := pixels [246, 287, 410, 451, 1230, 1271, 1394, 1435]
def topNext : Nat := pixels [937, 898, 978, 859, 939, 820, 900]
def botNext : Nat := pixels [781, 861, 742, 822, 703, 783, 744]

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem down : iter host.ca.step 2 (pic false top) = pic false topNext :=
  sound _ _ _ _ (by decide +kernel)
theorem up : iter host.ca.step 2 (pic false bottom) = pic false botNext :=
  sound _ _ _ _ (by decide +kernel)
theorem write : iter host.ca.step 8 (pic false (top ||| bottom)) = pic false mark :=
  sound _ _ _ _ (by decide +kernel)
theorem readZero : iter host.ca.step 14 (pic false probe) = pic false through :=
  sound _ _ _ _ (by decide +kernel)
theorem readOne :
    iter host.ca.step 8 (pic false (probe ||| flash)) = iter host.ca.step 8 (pic false flash) :=
  (sound after _ _ _ (by decide +kernel)).trans (sound after _ _ _ (by decide +kernel)).symm

#print axioms down
#print axioms up
#print axioms write
#print axioms readZero
#print axioms readOne

end CA.Echo453
