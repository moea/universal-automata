import Host
import HContactBase
namespace CA.Fabric.Path
open Gate Gate.Node
open CA.Echo.Port.Cross.Layout (Traffic moved moved_in moved_out routes arrivals departures access
  throughIn throughOut jack)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

structure Alignment (s : Node.Streams) (d : Traffic) (w : Fin 10 → Loader.Train) : Prop where
  load : ∀ j, s (loaderId j) = (w j).bits
  read : ∀ i, s (readId i) = Echo.Port.reply (d.W i) (d.A i)
  write : ∀ i, i≠0 → s (writeId i) = fun q => d.W i (q+1)
  probe : ∀ i, s (probeId i) = fun q => d.A i (q+1)
  cross : ∀ j q, s (crossId j) q = d.buses q j

variable {s : Node.Streams} {d : Traffic} {w : Fin 10 → Loader.Train}

def bankTx (i : Fin 9) :=
  replies i :: (routes i).map fun w =>
    portTag i (w.pos (w.t+128)) w.dir (w.t+144) (crossId w.bus)
def bankRx (i : Fin 9) :=
  probes i :: write i ++ ((routes i).map fun w =>
    portTag i (w.pos (w.t-128)) w.dir (w.t-112) (crossId w.bus))

theorem Alignment.loader (h : Alignment s d w) (i : Fin 10) :
    (Loader.source hostRule (by decide) (Loader.anchor (translate 1) i) (w i)).emit =
      Contact.signal s (Path.load i) := by
  simp only [Contact.signal,Path.load,h.load]
  rfl

theorem moved_tag (s : Node.Streams) (i : Fin 9) (p : Point) (m : Frame) (g id : Nat) :
    Contact.signal s (portTag i p m g id) =
      Relocate.signal (translate 1) (pin (jack i p m) g (s id)) :=
  (Relocate.pin_shift _ _ _ _).symm

theorem Alignment.into_cross (h : Alignment s d w) (i : Fin 9) (j : Echo.Port.Cross.Wire) :
    Contact.signal s (portTag i (j.pos (j.t-128)) j.dir (j.t-112) (crossId j.bus)) =
      Relocate.signal (translate 1) (throughIn d i j) := by
  rw [moved_tag,show s (crossId j.bus) = fun q => d.buses q j.bus by funext q; exact h.cross _ _]
  rfl

theorem Alignment.from_cross (h : Alignment s d w) (i : Fin 9) (j : Echo.Port.Cross.Wire) :
    Contact.signal s (portTag i (j.pos (j.t+128)) j.dir (j.t+144) (crossId j.bus)) =
      Relocate.signal (translate 1) (throughOut d i j) := by
  rw [moved_tag,show s (crossId j.bus) = fun q => d.buses q j.bus by funext q; exact h.cross _ _]
  rfl

theorem Alignment.bank_output (h : Alignment s d w) (i : Fin 9) (t : Nat) :
    (moved (translate 1) d i hostRule (by decide)).emit t = present s t (bankTx i) := by
  rw [moved_out]
  simp only [departures,bankTx,present,List.map_cons,List.map_map,Function.comp_def,
    replies,h.from_cross,moved_tag,h.read]

theorem Alignment.bank_input (h : Alignment s d w) (clock : d.W 0 = CA.Echo.Port.clockWrite)
    (i : Fin 9) (t : Nat) :
    (moved (translate 1) d i hostRule (by decide)).receive t = present s t (bankRx i) := by
  rw [moved_in _ _ clock]
  by_cases c : i=0
  · subst i
    simp only [access,arrivals,bankRx,present,Path.write,probes,Fin.val_zero,ite_true,List.drop_succ_cons,
      List.drop_zero,List.map_cons,List.map_map,Function.comp_def,List.nil_append,List.cons_append,
      h.into_cross,moved_tag,h.probe,show Echo.Port.Cross.Layout.period=Q by rfl]
  · have ne : i.val ≠ 0 := fun e => c (Fin.ext e)
    simp only [access,arrivals,bankRx,present,Path.write,probes,c,ne,ite_false,List.map_cons,
      List.map_map,Function.comp_def,List.nil_append,List.cons_append,h.into_cross,moved_tag,
      h.probe,h.write i c,show Echo.Port.Cross.Layout.period=Q by rfl]
    funext x y
    simp only [Assembly.cover,Assembly.join]
    simp [Bool.or_left_comm]

end CA.Fabric.Path
