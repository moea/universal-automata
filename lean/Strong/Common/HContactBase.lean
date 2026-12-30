import HTable
import GateRow
import PortMove
namespace CA.Fabric.Path
open Gate Gate.Node
open CA.Echo.Port.Cross.Layout (jack)
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def Anchor.tag (a : Anchor) (id : Nat) : Contact := ⟨a.jack,a.g,id⟩
def Span.leftTag (s : Span) := s.start.tag s.id
def Span.rightTag (s : Span) := s.stop.tag s.id

def precedes (a b : Contact) : Bool :=
  if a.jack.p.1=b.jack.p.1 then decide (a.jack.p.2 ≤ b.jack.p.2)
  else decide (a.jack.p.1 ≤ b.jack.p.1)

def gateSends := (List.finRange Row.stationCount).flatMap (fun i => (Row.cell i).outputs)
def gateReceives := (List.finRange Row.stationCount).flatMap (fun i => (Row.cell i).inputs)

def loaderId (j : Fin 10) := [48,62,50,51,52,53,63,64,65,66][j.val]?.getD 0
def load (j : Fin 10) : Contact :=
  ⟨Loader.jack (Loader.anchor (translate 1) j),16,loaderId j⟩
def loaderSends := (List.finRange 10).map load

def readId (j : Fin 9) := [49,54,56,58,60,55,57,59,61][j.val]?.getD 0
def writeId (j : Fin 9) := [0,24,31,38,45,26,33,40,47][j.val]?.getD 0
def probeId (j : Fin 9) := if j.val=0 then 1 else if j.val<5 then 2 else 72

def crossId (i : Nat) : Nat :=
  match i with
  | 729 => 49 | 734 => 54 | 735 => 55 | 736 => 56 | 737 => 57
  | 738 => 58 | 739 => 59 | 740 => 60 | 741 => 61
  | 755 | 756 | 758 | 759 => 2
  | 838 | 839 => 24 | 842 | 843 => 26 | 849 | 850 => 31 | 853 | 854 => 33
  | 860 | 861 => 38 | 864 | 865 => 40 | 871 | 872 => 45 | 875 | 876 => 47
  | 889 | 891 | 893 | 894 => 72
  | _ => 0

def portTag (i : Fin 9) (p : Point) (m : Frame) (g id : Nat) : Contact :=
  ⟨Relocate.jack (translate 1) (jack i p m),g,id⟩

def replies (i : Fin 9) : Contact := portTag i (10146,9897) .Y 144 (readId i)
def probes (i : Fin 9) : Contact := portTag i (9890,10153) .Y (Q-112) (probeId i)
def write (i : Fin 9) : List Contact :=
  if i.val=0 then [] else
    [portTag i (-108,149) .Y (Q-112) (writeId i), portTag i (149,-108) .X (Q-112) (writeId i)]

def bankSends := (List.finRange 9).flatMap fun i =>
  replies i :: (Echo.Port.Cross.Layout.routes i).map fun w =>
     portTag i (w.pos (w.t+128)) w.dir (w.t+144) (crossId w.bus)

def bankReceives := (List.finRange 9).flatMap fun i =>
  probes i :: write i ++ ((Echo.Port.Cross.Layout.routes i).map fun w =>
     portTag i (w.pos (w.t-128)) w.dir (w.t-112) (crossId w.bus))

def allSends := gateSends ++ loaderSends ++ bankSends
def allReceives := gateReceives ++ bankReceives

end CA.Fabric.Path
