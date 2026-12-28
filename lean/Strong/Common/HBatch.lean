import HScan
namespace CA.Fabric.Path
open Table
set_option maxRecDepth 24000
set_option maxHeartbeats 0

structure Cursor where
  n : Nat
  earlier : List Rect

def Cursor.check (p : Cursor) (s : List Span) := scan p.n p.earlier s

def Cursor.advance (p : Cursor) : List Span → Cursor
  | [] => p
  | s::ss =>
    let earlier := if p.n = s.bus then p.earlier else []
    Cursor.advance ⟨s.bus,boxes s ++ earlier⟩ ss

theorem Cursor.append (p : Cursor) (x y : List Span)
    (hx : p.check x = true) (hy : (p.advance x).check y = true) :
    p.check (x++y) = true := by
  induction x generalizing p with
  | nil => exact hy
  | cons s x ih =>
    let earlier := if p.n = s.bus then p.earlier else []
    let next : Cursor := ⟨s.bus,boxes s ++ earlier⟩
    rw [check,scan,Bool.and_eq_true] at hx
    have e := ih next hx.2 hy
    rw [check,List.cons_append,scan,Bool.and_eq_true]
    exact ⟨hx.1,e⟩

def batch0 : Cursor := ⟨0,[]⟩
theorem sub0 : batch0.check piece0 = true := by decide +kernel
def batch1 := batch0.advance piece0
theorem sub1 : batch1.check piece1 = true := by decide +kernel
def batch2 := batch1.advance piece1
theorem sub2 : batch2.check piece2 = true := by decide +kernel
def batch3 := batch2.advance piece2
theorem sub3 : batch3.check piece3 = true := by decide +kernel
def batch4 := batch3.advance piece3
theorem sub4 : batch4.check piece4 = true := by decide +kernel
def batch5 := batch4.advance piece4
theorem sub5 : batch5.check piece5 = true := by decide +kernel
def batch6 := batch5.advance piece5
theorem sub6 : batch6.check piece6 = true := by decide +kernel
def batch7 := batch6.advance piece6
theorem sub7 : batch7.check piece7 = true := by decide +kernel
def batch8 := batch7.advance piece7
theorem sub8 : batch8.check piece8 = true := by decide +kernel
def batch9 := batch8.advance piece8
theorem sub9 : batch9.check piece9 = true := by decide +kernel
def batch10 := batch9.advance piece9
theorem sub10 : batch10.check piece10 = true := by decide +kernel
def batch11 := batch10.advance piece10
theorem sub11 : batch11.check piece11 = true := by decide +kernel
def batch12 := batch11.advance piece11
theorem sub12 : batch12.check piece12 = true := by decide +kernel
def batch13 := batch12.advance piece12
theorem sub13 : batch13.check piece13 = true := by decide +kernel
def batch14 := batch13.advance piece13
theorem sub14 : batch14.check piece14 = true := by decide +kernel
def batch15 := batch14.advance piece14
theorem sub15 : batch15.check piece15 = true := by decide +kernel
def batch16 := batch15.advance piece15
theorem sub16 : batch16.check piece16 = true := by decide +kernel
def batch17 := batch16.advance piece16
theorem sub17 : batch17.check piece17 = true := by decide +kernel
def batch18 := batch17.advance piece17
theorem sub18 : batch18.check piece18 = true := by decide +kernel
def batch19 := batch18.advance piece18
theorem sub19 : batch19.check piece19 = true := by decide +kernel
def batch20 := batch19.advance piece19
theorem sub20 : batch20.check piece20 = true := by decide +kernel
def batch21 := batch20.advance piece20
theorem sub21 : batch21.check piece21 = true := by decide +kernel
def batch22 := batch21.advance piece21
theorem sub22 : batch22.check piece22 = true := by decide +kernel
def batch23 := batch22.advance piece22
theorem sub23 : batch23.check piece23 = true := by decide +kernel
def batch24 := batch23.advance piece23
theorem sub24 : batch24.check piece24 = true := by decide +kernel
def batch25 := batch24.advance piece24
theorem sub25 : batch25.check piece25 = true := by decide +kernel
def batch26 := batch25.advance piece25
theorem sub26 : batch26.check piece26 = true := by decide +kernel
def batch27 := batch26.advance piece26
theorem sub27 : batch27.check piece27 = true := by decide +kernel
def batch28 := batch27.advance piece27
theorem sub28 : batch28.check piece28 = true := by decide +kernel
def batch29 := batch28.advance piece28
theorem sub29 : batch29.check piece29 = true := by decide +kernel
def batch30 := batch29.advance piece29
theorem sub30 : batch30.check piece30 = true := by decide +kernel
def batch31 := batch30.advance piece30
theorem sub31 : batch31.check piece31 = true := by decide +kernel
def batch32 := batch31.advance piece31
theorem sub32 : batch32.check piece32 = true := by decide +kernel
def batch33 := batch32.advance piece32
theorem sub33 : batch33.check piece33 = true := by decide +kernel
def batch34 := batch33.advance piece33
theorem sub34 : batch34.check piece34 = true := by decide +kernel
def batch35 := batch34.advance piece34
theorem sub35 : batch35.check piece35 = true := by decide +kernel
def batch36 := batch35.advance piece35
theorem sub36 : batch36.check piece36 = true := by decide +kernel
def batch37 := batch36.advance piece36
theorem sub37 : batch37.check piece37 = true := by decide +kernel
def batch38 := batch37.advance piece37
theorem sub38 : batch38.check piece38 = true := by decide +kernel
def batch39 := batch38.advance piece38
theorem sub39 : batch39.check piece39 = true := by decide +kernel
def batch40 := batch39.advance piece39
theorem sub40 : batch40.check piece40 = true := by decide +kernel
def batch41 := batch40.advance piece40
theorem sub41 : batch41.check piece41 = true := by decide +kernel
def batch42 := batch41.advance piece41
theorem sub42 : batch42.check piece42 = true := by decide +kernel
def batch43 := batch42.advance piece42
theorem sub43 : batch43.check piece43 = true := by decide +kernel
def batch44 := batch43.advance piece43
theorem sub44 : batch44.check piece44 = true := by decide +kernel
def batch45 := batch44.advance piece44
theorem sub45 : batch45.check piece45 = true := by decide +kernel
def batch46 := batch45.advance piece45
theorem sub46 : batch46.check piece46 = true := by decide +kernel
def batch47 := batch46.advance piece46
theorem sub47 : batch47.check piece47 = true := by decide +kernel
def batch48 := batch47.advance piece47
theorem sub48 : batch48.check piece48 = true := by decide +kernel
def batch49 := batch48.advance piece48
theorem sub49 : batch49.check piece49 = true := by decide +kernel
def batch50 := batch49.advance piece49
theorem sub50 : batch50.check piece50 = true := by decide +kernel
def batch51 := batch50.advance piece50
theorem sub51 : batch51.check piece51 = true := by decide +kernel
def batch52 := batch51.advance piece51
theorem sub52 : batch52.check piece52 = true := by decide +kernel
def batch53 := batch52.advance piece52
theorem sub53 : batch53.check piece53 = true := by decide +kernel
def batch54 := batch53.advance piece53
theorem sub54 : batch54.check piece54 = true := by decide +kernel
def batch55 := batch54.advance piece54
theorem sub55 : batch55.check piece55 = true := by decide +kernel
def batch56 := batch55.advance piece55
theorem sub56 : batch56.check piece56 = true := by decide +kernel
def batch57 := batch56.advance piece56
theorem sub57 : batch57.check piece57 = true := by decide +kernel
def batch58 := batch57.advance piece57
theorem sub58 : batch58.check piece58 = true := by decide +kernel
def batch59 := batch58.advance piece58
theorem sub59 : batch59.check piece59 = true := by decide +kernel
def batch60 := batch59.advance piece59
theorem sub60 : batch60.check piece60 = true := by decide +kernel
def batch61 := batch60.advance piece60
theorem sub61 : batch61.check piece61 = true := by decide +kernel
def batch62 := batch61.advance piece61
theorem sub62 : batch62.check piece62 = true := by decide +kernel
def batch63 := batch62.advance piece62
theorem sub63 : batch63.check piece63 = true := by decide +kernel
def batch64 := batch63.advance piece63
theorem sub64 : batch64.check piece64 = true := by decide +kernel
def batch65 := batch64.advance piece64
theorem sub65 : batch65.check piece65 = true := by decide +kernel
def batch66 := batch65.advance piece65

theorem measured : scan 0 [] Table.rows = true := by
  change batch0.check Table.pieces.flatten = true
  unfold Table.pieces
  rw [List.flatten_cons]
  refine Cursor.append batch0 _ _ sub0 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch1 _ _ sub1 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch2 _ _ sub2 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch3 _ _ sub3 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch4 _ _ sub4 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch5 _ _ sub5 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch6 _ _ sub6 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch7 _ _ sub7 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch8 _ _ sub8 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch9 _ _ sub9 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch10 _ _ sub10 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch11 _ _ sub11 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch12 _ _ sub12 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch13 _ _ sub13 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch14 _ _ sub14 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch15 _ _ sub15 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch16 _ _ sub16 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch17 _ _ sub17 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch18 _ _ sub18 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch19 _ _ sub19 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch20 _ _ sub20 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch21 _ _ sub21 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch22 _ _ sub22 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch23 _ _ sub23 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch24 _ _ sub24 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch25 _ _ sub25 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch26 _ _ sub26 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch27 _ _ sub27 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch28 _ _ sub28 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch29 _ _ sub29 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch30 _ _ sub30 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch31 _ _ sub31 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch32 _ _ sub32 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch33 _ _ sub33 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch34 _ _ sub34 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch35 _ _ sub35 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch36 _ _ sub36 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch37 _ _ sub37 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch38 _ _ sub38 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch39 _ _ sub39 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch40 _ _ sub40 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch41 _ _ sub41 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch42 _ _ sub42 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch43 _ _ sub43 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch44 _ _ sub44 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch45 _ _ sub45 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch46 _ _ sub46 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch47 _ _ sub47 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch48 _ _ sub48 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch49 _ _ sub49 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch50 _ _ sub50 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch51 _ _ sub51 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch52 _ _ sub52 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch53 _ _ sub53 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch54 _ _ sub54 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch55 _ _ sub55 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch56 _ _ sub56 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch57 _ _ sub57 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch58 _ _ sub58 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch59 _ _ sub59 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch60 _ _ sub60 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch61 _ _ sub61 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch62 _ _ sub62 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch63 _ _ sub63 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch64 _ _ sub64 ?_
  rw [List.flatten_cons]
  refine Cursor.append batch65 _ _ sub65 ?_
  rfl
#print axioms measured
end CA.Fabric.Path
