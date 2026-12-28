import Rounds
namespace CA.Board.Program
open Rule54Lean Tag SourceMachine Stream15 Stream15.Controller CA.Echo
variable (P : Program)

theorem cover (q : Nat) (h : P.checkAt 0 ≤ q) :
    ∃ n i, q=P.checkAt n+i ∧ i<P.checkAt n := by
  have exp (n : Nat) : P.checkAt n=2^(P.m+n+1) := by
    rw [checkAt,start,Nat.pow_succ,Nat.mul_comm]
  rw [exp,Nat.add_zero] at h
  obtain ⟨k,l,r⟩ := CA.Diagonal.Pair.bracket q (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
  have ge : P.m+1≤k := by
    by_cases z : P.m+1≤k
    · exact z
    have a := Nat.pow_le_pow_right (show 0<2 by decide) (show k+1≤P.m+1 by omega)
    rw [Nat.pow_succ] at a; omega
  let n := k-(P.m+1)
  have e : P.checkAt n=2^k := by rw [exp,show P.m+n+1=k by unfold n; omega]
  refine ⟨n,q-2^k,?_⟩
  rw [e]; omega

theorem trains (n i : Nat) (j : Lane) :
    project j (P.trainAt n i)=true ↔
    ∃ k, i=3*(2*(n+1)+1+k) ∧ track (project j) P.rows (n+1) k=true := by
  let b := 2*(n+1)+1
  rw [trainAt,show none :: packet (P.rows (n+1))=[none] ++ packet (P.rows (n+1)) by rfl,
      ←List.append_assoc,←List.replicate_succ']
  unfold atSlot track
  change project j (if i%3=0 then (List.replicate b none ++ _).getD (i/3) none else none)=true ↔ _
  split
  next res =>
    by_cases small : i/3<b
    · have no : (List.replicate b (none : Sample) ++ packet (P.rows (n+1))).getD (i/3) none=none := by
        simp [List.getD,List.getElem?_append_left (show i/3<(List.replicate b (none : Sample)).length by simpa),
          small]
      rw [no,blank_project]
      constructor
      · intro e; contradiction
      rintro ⟨k,eq,_⟩
      unfold b at small; omega
    have look : (List.replicate b (none : Sample) ++ packet (P.rows (n+1))).getD (i/3) none =
        (packet (P.rows (n+1))).getD (i/3-b) none := by
      simp [List.getD,List.getElem?_append_right (show (List.replicate b (none : Sample)).length ≤ i/3 by
        simp; omega)]
    rw [look]
    unfold b at *
    constructor
    · intro h; exact ⟨_,by omega,h⟩
    rintro ⟨k,eq,h⟩
    rwa [show i/3-(2*(n+1)+1)=k by omega]
  next bad =>
    rw [blank_project]
    constructor
    · intro h; contradiction
    rintro ⟨k,eq,_⟩; omega

theorem bounded (rows : P.rows=written P.x) (j : Lane) (n k : Nat)
    (h : track (project j) P.rows n k=true) : k<P.x.row.length+2*n := by
  by_cases ge : k<P.x.row.length+2*n
  · exact ge
  have w : (packet (P.rows n)).length≤k := by
    rw [size_packet,rows,written]
    split
    · rw [size_frame]; omega
    · simp
  simp [track,List.getD,List.getElem?_eq_none w,blank_project] at h

theorem match_dest {n i : Nat} (c : Nat) (hc : c=1 ∨ c=2)
    (h : P.Window n) (hi : i<P.checkAt n) (j : Lane)
    (bit : pick j (command (E P (P.checkAt n+i)))=true) :
    E P (P.checkAt n+i) 11=decide (c=2) ↔ start P.m (n+1)%3=c := by
  have ne : P.trainAt n i≠none := by
    intro eq
    rw [h.data i hi,eq] at bit
    rw [show pick j (outputs none)=false from blank_project j] at bit
    contradiction
  rw [h.dest i hi ne,double]
  change _ ↔ P.checkAt n%3=c
  have r := P.residue n
  rcases hc with rfl|rfl <;> simp <;> omega

theorem later (size : P.Size) (rows : P.rows=written P.x) (c : Nat) (j : Lane) (hc : c=1 ∨ c=2)
    (q : Nat) : P.commanded c j q=true ↔
      ∃ n i, i < P.x.row.length+2*(n+1) ∧ start P.m (n+1)%3=c ∧
        track (project j) P.rows (n+1) i=true ∧ slot P.m 6 (n+1) i=q := by
  rw [P.command_iff]
  constructor
  · rintro ⟨t,eq,sel,bit⟩
    by_cases early : t<P.checkAt 0
    · rw [(P.launch.2 t early).2,show pick j (outputs none)=false from blank_project j] at bit
      contradiction
    obtain ⟨n,i,rfl,hi⟩ := P.cover t (by omega)
    have h := P.valid size rows n
    have bs := (P.match_dest c hc h hi j bit).mp sel
    rw [h.data i hi] at bit
    obtain ⟨k,ik,v⟩ := (P.trains n i j).mp bit
    refine ⟨n,k,P.bounded rows j _ _ v,bs,v,?_⟩
    rw [slot,double]; unfold checkAt at eq; omega
  rintro ⟨n,k,hk,bs,v,rfl⟩
  let i := 3*(2*(n+1)+1+k)
  have hi : i<P.checkAt n := by
    unfold i checkAt
    unfold Size at size
    have := room size n
    omega
  have h := P.valid size rows n
  have bit : pick j (command (E P (P.checkAt n+i)))=true := by
    rw [h.data i hi]
    exact (P.trains n i j).mpr ⟨k,rfl,v⟩
  refine ⟨_,?_,(P.match_dest c hc h hi j bit).mpr bs,bit⟩
  rw [slot,double]; unfold i checkAt; omega

#print axioms later
end CA.Board.Program
