import HEnvelope
import HTable
/-! A sweep through the ordered span table. Each span is checked against
earlier spans of the same bus, including those across a storage cut. -/
namespace CA.Fabric.Path
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def hull (l : Leg) := l.box false false
def boxes (s : Span) := s.legs.map hull
def clear (a b : List Rect) := a.all (fun x => b.all x.apart)
def internal : List Rect → Bool
  | [] => true
  | a::w => (w.drop 1).all a.apart && internal w

def scan (n : Nat) (before : List Rect) : List Span → Bool
  | [] => true
  | s::ss =>
    let now := boxes s
    let past := if n=s.bus then before else []
    (decide (n≤s.bus) && internal now && clear past now) && scan s.bus (now++past) ss

def Across (a b : List Rect) := ∀ x ∈ a, ∀ y ∈ b, x.apart y = true

theorem cleared (a b : List Rect) (h : clear a b = true) : Across a b := by
  simpa only [clear,List.all_eq_true,Across] using h

def Forward (n : Nat) (p : List Rect) (s : Span) :=
  n ≤ s.bus ∧ (n=s.bus → Across p (boxes s))

def SameClear (s t : Span) := s.bus=t.bus → Across (boxes s) (boxes t)

theorem scanned (n : Nat) (p : List Rect) (ss : List Span) (h : scan n p ss = true) :
    (∀ s ∈ ss, internal (boxes s) = true ∧ Forward n p s) ∧ ss.Pairwise SameClear := by
  induction ss generalizing n p with
  | nil => simp
  | cons s ss ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    let past := if n=s.bus then p else []
    have room := cleared past (boxes s) h.1.2
    obtain ⟨tail,sep⟩ := ih s.bus (boxes s++past) h.2
    have le := h.1.1.1
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,sep⟩⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨h.1.1.2,le,fun e => by simpa [past,e] using room⟩
      · obtain ⟨u,v,g⟩ := tail t ht
        refine ⟨u,by omega,?_⟩
        intro e x hx
        have eq : n=s.bus := by omega
        exact g (by omega) x (List.mem_append.mpr (.inr (by simpa [past,eq] using hx)))
    · intro t ht e x hx
      exact (tail t ht).2.2 e x (List.mem_append.mpr (.inl hx))

theorem internal_clear (ls : List Leg) (ts : List Trip)
    (hs : internal (ls.map hull) = true) (ha : Aligned ls ts) (hc : Chained ts) :
    ts.Pairwise (fun a b => Apart a.part b.part) := by
  induction ha with
  | nil => simp
  | @cons l t ls ts r g ih =>
    simp only [List.map_cons,internal,Bool.and_eq_true] at hs
    cases g with
    | nil => simp
    | @cons q u qs us k h =>
      obtain ⟨j,f⟩ := hc
      refine List.pairwise_cons.mpr ⟨?_,ih hs.2 f⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact j.2
      obtain ⟨x,hx,hv⟩ := h.exists_left hv
      exact r.apart hv (List.all_eq_true.mp hs.1 (hull x) (List.mem_map_of_mem hx))

theorem elsewhere (s t : Span) (hs : s.check=true) (ht : t.check=true)
    (bs bt : Nat → Bool) (h : Across (boxes s) (boxes t))
    (a : Trip) (ha : a ∈ s.trips hs bs) (b : Trip) (hb : b ∈ t.trips ht bt) :
    Apart a.part b.part := by
  obtain ⟨u,hu,p⟩ := s.member hs bs a ha
  obtain ⟨v,hv,q⟩ := t.member ht bt b hb
  exact p.apart q (h (hull u) (List.mem_map_of_mem hu) (hull v) (List.mem_map_of_mem hv))

end CA.Fabric.Path
