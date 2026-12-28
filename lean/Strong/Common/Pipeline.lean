import Stimulus

/-! Register and route delays of the actual wires. An input symbol
uses five latches and one flight. A new command uses two latches and
one flight. Both banks continue to issue all probes. -/
namespace CA.Board
open Stream15 CA.Echo
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

abbrev Lane := Fin 4
abbrev Quad := Bool × Bool × Bool × Bool

def pick (j : Lane) (v : Quad) :=
  match j with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def project (j : Lane) (v : Sample) := pick j (outputs v)

def write (c : Nat) (j : Lane) (e : Env) :=
  if c=1 then pick j (out_aV e,out_aE e,out_aL e,out_aR e)
  else pick j (out_bV e,out_bE e,out_bL e,out_bR e)

def loading (e : Env) := (e 63,e 64,e 65,e 66)
private def reg (j : Lane) (i : Nat) := i+7*j.val

theorem blank_project (j : Lane) : project j none = false := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := (by decide : ∀ k : Lane, k=0 ∨ k=1 ∨ k=2 ∨ k=3) j
  rcases cases with rfl|rfl|rfl|rfl <;> rfl

private theorem wires (j : Lane) (e : Env) :
    feedback e (reg j 20) = pick j (loading e) ∧
    feedback e (reg j 21) = e (reg j 20) ∧
    feedback e (reg j 22) = e (reg j 21) ∧
    feedback e (reg j 23) = (e (reg j 22) || (!e 11 && pick j (command e))) ∧
    feedback e (reg j 24) = e (reg j 23) ∧
    feedback e (reg j 25) = (e 11 && pick j (command e)) ∧
    feedback e (reg j 26) = e (reg j 25) ∧
    write 1 j e = e (reg j 24) ∧ write 2 j e = e (reg j 26) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := (by decide : ∀ k : Lane, k=0 ∨ k=1 ∨ k=2 ∨ k=3) j
  rcases cases with rfl|rfl|rfl|rfl
  · exact ⟨reg_initV_0 e,reg_initV_1 e,reg_initV_2 e,reg_outaV_0 e,reg_outaV_1 e,
      reg_outbV_0 e,reg_outbV_1 e,port_aV e,port_bV e⟩
  · exact ⟨reg_initE_0 e,reg_initE_1 e,reg_initE_2 e,reg_outaE_0 e,reg_outaE_1 e,
      reg_outbE_0 e,reg_outbE_1 e,port_aE e,port_bE e⟩
  · exact ⟨reg_initL_0 e,reg_initL_1 e,reg_initL_2 e,reg_outaL_0 e,reg_outaL_1 e,
      reg_outbL_0 e,reg_outbL_1 e,port_aL e,port_bL e⟩
  · exact ⟨reg_initR_0 e,reg_initR_1 e,reg_initR_2 e,reg_outaR_0 e,reg_outaR_1 e,
      reg_outbR_0 e,reg_outbR_1 e,port_aR e,port_bR e⟩

namespace Program
variable (P : Program)

theorem phases (q : Nat) : E P q 2=decide (q%3=1) ∧ E P q 3=decide (q%3=2) := by
  induction q with
  | zero => exact ⟨P.initial 2 (by decide) (by decide),P.initial 3 (by decide) (by decide)⟩
  | succ q ih => exact schedule (P.next q) q ih.1 ih.2

theorem probes (q : Nat) :
    out_probeA (E P q) = Port.listens 1 (q+1) ∧
    out_probeB (E P q) = Port.listens 2 (q+1) ∧
    out_probeClock (E P q) = Port.clockRead (q+1) := by
  rw [port_probeA,port_probeB,port_probeClock,(P.phases q).1,(P.phases q).2]
  refine ⟨?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp [Port.listens,Port.clockRead] <;> omega

private theorem wire (q : Nat) (j : Lane) :
    E P (q+1) (reg j 20) = pick j (loading (E P q)) ∧
    E P (q+1) (reg j 21) = E P q (reg j 20) ∧
    E P (q+1) (reg j 22) = E P q (reg j 21) ∧
    E P (q+1) (reg j 23) = (E P q (reg j 22) || (!E P q 11 && pick j (command (E P q)))) ∧
    write 1 j (E P (q+1)) = E P q (reg j 23) ∧
    E P (q+1) (reg j 25) = (E P q 11 && pick j (command (E P q))) ∧
    write 2 j (E P (q+1)) = E P q (reg j 25) := by
  obtain ⟨a,b,c,d,e,f,g,_,_⟩ := wires j (E P q)
  obtain ⟨_,_,_,_,_,_,_,u,v⟩ := wires j (E P (q+1))
  have step (i : Nat) (hl : 20≤i) (hr : i ≤26) :=
    P.next q (reg j i) (by unfold reg; omega) (by unfold reg; omega)
  rw [u,v,step 20 (by decide) (by decide),step 21 (by decide) (by decide),
    step 22 (by decide) (by decide),step 23 (by decide) (by decide),
    step 24 (by decide) (by decide),step 25 (by decide) (by decide),
    step 26 (by decide) (by decide)]
  exact ⟨a,b,c,d,e,f,g⟩

theorem delayed (j : Lane) (q : Nat) :
    E P q (reg j 22) = (decide (3≤q) && pick j (loading (E P (q-3)))) := by
  have init (i : Nat) (lo : 20≤i) (hi : i≤26) :=
    P.initial (reg j i) (by unfold reg; omega) (by unfold reg; omega)
  cases q with
  | zero => exact init 22 (by decide) (by decide)
  | succ q =>
    rw [(P.wire q j).2.2.1]
    cases q with
    | zero => exact init 21 (by decide) (by decide)
    | succ q =>
      rw [(P.wire q j).2.1]
      cases q with
      | zero => exact init 20 (by decide) (by decide)
      | succ q =>
        rw [(P.wire q j).1]
        simp

def issued (c : Nat) (j : Lane) (q : Nat) :=
  if 0<q then write c j (E P (q-1)) else false

def loaded (c : Nat) (j : Lane) (q : Nat) :=
  decide (c=1) && decide (6≤q) && pick j (loading (E P (q-6)))

def commanded (c : Nat) (j : Lane) (q : Nat) :=
  decide (3≤q) && decide (E P (q-3) 11 = decide (c=2)) && pick j (command (E P (q-3)))

theorem pipeline (c : Nat) (j : Lane) (q : Nat) (hc : c=1 ∨ c=2) :
    P.issued c j q = (P.loaded c j q || P.commanded c j q) := by
  by_cases early : q<3
  · have no : P.loaded c j q = false ∧ P.commanded c j q = false := by
      simp [loaded,commanded,show ¬6≤q by omega,show ¬3≤q by omega]
    rw [no.1,no.2,issued]
    have init (i : Nat) (lo : 20≤i) (hi : i≤26) :=
      P.initial (reg j i) (by unfold reg; omega) (by unfold reg; omega)
    obtain ⟨_,_,_,_,_,_,_,a,b⟩ := wires j (E P 0)
    obtain ⟨_,_,_,_,u,_,v⟩ := P.wire 0 j
    have cases : q=0 ∨ q=1 ∨ q=2 := by omega
    rcases cases with rfl|rfl|rfl
    · rfl
    · change write c j (E P 0) = false
      rcases hc with rfl|rfl
      · exact a.trans (init _ (by decide) (by decide))
      · exact b.trans (init _ (by decide) (by decide))
    · change write c j (E P (0+1)) = false
      rcases hc with rfl|rfl
      · exact u.trans (init _ (by decide) (by decide))
      · exact v.trans (init _ (by decide) (by decide))
  obtain ⟨n,rfl⟩ : ∃ n, q=n+3 := ⟨q-3,by omega⟩
  obtain ⟨_,_,_,a,_,b,_⟩ := P.wire n j
  obtain ⟨_,_,_,_,u,_,v⟩ := P.wire (n+1) j
  change write c j (E P (n+1+1)) = _
  have sub : n+3-6=n-3 := by omega
  have l : 6 ≤ n+3 ↔ 3≤n := by omega
  rcases hc with rfl|rfl
  · rw [u,a,P.delayed]
    simp [loaded,commanded,l,sub]
  rw [v,b]
  simp [loaded,commanded]

#print axioms probes
#print axioms pipeline

theorem initial_write (c : Nat) (j : Lane) (q : Nat) (boot : P.rows 0 = P.x.row) :
    P.loaded c j q = true ↔
      ∃ i<P.x.row.length, start P.m 0%3=c ∧ track (project j) P.rows 0 i=true ∧
        slot P.m 6 0 i=q := by
  have first : start P.m 0%3=1 := by
    rw [start,Nat.add_zero,power_phase,if_pos P.even]
  have atIndex (i : Nat) : pick j (loading (E P (2^P.m+3*i))) =
      track (project j) P.rows 0 i := by
    rw [track,boot,project]
    exact congrArg (pick j) (P.load i)
  have eq (i : Nat) : slot P.m 6 0 i=2^P.m+6+3*i := rfl
  simp only [loaded,Bool.and_eq_true,decide_eq_true_eq,first,eq]
  constructor
  · rintro ⟨⟨rfl,late⟩,on⟩
    by_cases h : ∃ i<P.x.row.length, q-6=2^P.m+3*i
    · obtain ⟨i,hi,hit⟩ := h
      rw [hit,atIndex i] at on
      exact ⟨i,hi,rfl,on,by omega⟩
    have no := congrArg (pick j) (P.no_load (q-6) (fun i hi eq => h ⟨i,hi,eq⟩))
    change pick j (loading (E P (q-6))) = project j none at no
    rw [blank_project,on] at no
    contradiction
  · rintro ⟨i,hi,rfl,on,rfl⟩
    have := Nat.two_pow_pos P.m
    rw [show 2^P.m+6+3*i-6=2^P.m+3*i by omega,atIndex i,on]
    exact ⟨⟨rfl,by omega⟩,rfl⟩

theorem command_iff (c : Nat) (j : Lane) (q : Nat) :
    P.commanded c j q = true ↔
      ∃ t, t+3=q ∧ E P t 11 = decide (c=2) ∧ pick j (command (E P t))=true := by
  simp only [commanded,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,s⟩,a⟩
    exact ⟨q-3,by omega,s,a⟩
  · rintro ⟨t,rfl,s,a⟩
    rw [Nat.add_sub_cancel]
    exact ⟨⟨by omega,s⟩,a⟩

theorem write_stream (c : Nat) (j : Lane) (hc : c=1 ∨ c=2) (boot : P.rows 0 = P.x.row)
    (later : ∀ q, P.commanded c j q = true ↔
      ∃ n i, i < P.x.row.length+2*(n+1) ∧ start P.m (n+1)%3=c ∧
        track (project j) P.rows (n+1) i=true ∧ slot P.m 6 (n+1) i=q) :
    P.issued c j = Port.writes P.m 6 P.x.row.length c (track (project j) P.rows) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [P.pipeline c j q hc,Bool.or_eq_true,P.initial_write c j q boot,later,Port.writes_iff]
  constructor
  · rintro (⟨i,h,a,b,d⟩ | ⟨n,i,h,a,b,d⟩)
    · exact ⟨0,i,h,a,b,d⟩
    · exact ⟨n+1,i,h,a,b,d⟩
  · rintro ⟨n,i,h,a,b,d⟩
    cases n with
    | zero => exact .inl ⟨i,h,a,b,d⟩
    | succ n => exact .inr ⟨n,i,h,a,b,d⟩

#print axioms initial_write
#print axioms write_stream
end Program
end CA.Board
