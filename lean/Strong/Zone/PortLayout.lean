import Host
import PortWindows

/-! Only two flights cross the memory of the zone controller. Their schedule and the
    three incoming leads are checked against the physical route table
    by the contact check. Here the bits on the two flights are arbitrary. -/
namespace CA.Echo.Port.Cross.Layout

abbrev Index := Fin 1
abbrev Streams := Index → Stream

def routes (_ : Index) : List Wire :=
  let s := 2^132
  let p := 2^176/4096
  let t := 2869*p + 114325*s
  [⟨1283*p + 35*s - 9992, 27*(s:Int), .cw, 442⟩,
   ⟨if hostRule = 453 then t-7 else t+7, -27*(s:Int), .ccw, 2240⟩]

theorem checked (i : Index) : check (2^176) (routes i) = true := by
  unfold routes
  decide +kernel

def setup (r : Nat) (hr : r ∈ [453,461]) : Setup :=
  ⟨r,hr,176,by decide,by decide,10000,by decide,by decide,by decide⟩

def cuts (r : Nat) (hr : r ∈ [453,461]) (i : Index)
    (W : Stream) (q : Nat) (b : Inputs) (t : Nat) : Gate.Movie r 1 :=
  strip (setup r hr) W q (routes i) (checked i) b t

#print axioms checked
end CA.Echo.Port.Cross.Layout
