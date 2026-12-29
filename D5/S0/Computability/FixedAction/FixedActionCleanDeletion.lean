/- GID: D5/S0/Computability/FixedAction/FixedActionCleanDeletion
   generality: I
   mirror-B: D5/B/S0/Computability/FixedAction/FixedActionCleanDeletion
   mirror-E: none(waiver:exact-finite-certificate)
   anchors: []
   utility: none
   digest: Actual arbitrary-predicate fixed-receipt deletion and finite wheel-symbol clean cliques. -/
import D5.S0.Computability.FixedAction.FixedActionRelationClosure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace D5.S0.Computability.FixedAction.FixedActionCleanDeletion
open D5.S0.Computability.ExactCheckProtocol
open D5.S0.Computability.FixedAction.FixedActionRelationClosure

variable {I J : Type} {d : ℕ}

def deleteProtocol (p : Protocol I (d+1)) (e : J → I) (t : Fin (d+1)) :
    Protocol J d where
  alice j u := p.alice (e j) (t.succAbove u)
  bob j u := p.bob (e j) (t.succAbove u)

def liftPred (e : J → I) (t : Fin (d+1)) (v : J → Bool)
    (P : I → (Fin (d+1) → Bool) → Bool) : J → (Fin d → Bool) → Bool :=
  fun j r => P (e j) (Fin.insertNth t (v j) r)

/-- For every ordered cross in the selected labels, the fixed local bits at the
deleted position are jointly attainable. Noise is independent by the model. -/
def CleanAt (p : Protocol I (d+1)) (e : J → I) (t : Fin (d+1))
    (u v : J → Bool) : Prop :=
  ∀ i j : J, (∃ z : Bool, rawReceipt (p.alice (e i) t) (p.bob (e j) t) z = u i) ∧
    (∃ z : Bool, rawReceipt (p.bob (e j) t) (p.alice (e i) t) z = v j)

/-- The actual shortened protocol has exactly the original answers on the
selected labels for every independent noise vector. -/
theorem delete_valid (p : Protocol I (d+1)) (e : J → I)
    (he : Function.Injective e) (t : Fin (d+1)) (u v : J → Bool)
    (hc : CleanAt p e t u v) (P Q : I → (Fin (d+1) → Bool) → Bool)
    (R : I → I → Bool) (h : BooleanProtocolValid p P Q R) :
    BooleanProtocolValid (deleteProtocol p e t) (liftPred e t u P)
      (liftPred e t v Q) (fun i j => R (e i) (e j)) := by
  refine ⟨?_,fun i=>h.2.1 (e i),?_⟩
  · intro i j z
    obtain ⟨⟨za,ha⟩,⟨zb,hb⟩⟩ := hc i j
    let z' : Noise (d+1) := Fin.insertNth t (za,zb) z
    have ea : receiptsA p (e i) (e j) (fun w => (z' w).1) =
        Fin.insertNth t (u i) (receiptsA (deleteProtocol p e t) i j
          (fun w => (z w).1)) := by
      funext k
      rcases Fin.eq_self_or_eq_succAbove t k with rfl | ⟨k,rfl⟩
      · simpa [receiptsA,z'] using ha
      · simp [receiptsA,z',deleteProtocol]
    have eb : receiptsB p (e i) (e j) (fun w => (z' w).2) =
        Fin.insertNth t (v j) (receiptsB (deleteProtocol p e t) i j
          (fun w => (z w).2)) := by
      funext k
      rcases Fin.eq_self_or_eq_succAbove t k with rfl | ⟨k,rfl⟩
      · simpa [receiptsB,z'] using hb
      · simp [receiptsB,z',deleteProtocol]
    simpa only [ea,eb,liftPred] using h.1 (e i) (e j) z'
  · intro i j hij
    exact h.2.2 (e i) (e j) (fun h => hij (he h))

/-- Finite canonical code: S00,S01,S10,S11,A0,A1,B0,B1,L. -/
abbrev Symbol := Fin 9

def aAct : Symbol → Action := ![.send false,.send false,.send true,.send true,
  .send false,.send true,.listen false,.listen false,.listen false]
def bAct : Symbol → Action := ![.send false,.send true,.send false,.send true,
  .listen false,.listen false,.send false,.send true,.listen false]

def possible (a b : Action) (bit : Bool) : Bool :=
  (rawReceipt a b false == bit) || (rawReceipt a b true == bit)

def clean (S : Finset Symbol) : Prop :=
  ∀ i ∈ S, ∃ u v : Bool, ∀ j ∈ S,
    possible (aAct i) (bAct j) u = true ∧
    possible (bAct i) (aAct j) v = true

/-- S and D patterns followed by the four wheel triangles. -/
def pattern : Fin 9 → Finset Symbol := ![
  {0,1,2,3}, {0,4,6,8}, {1,4,7,8}, {2,5,6,8}, {3,5,7,8},
  {0,1,4}, {2,3,5}, {0,2,6}, {1,3,7}]

instance (S : Finset Symbol) : Decidable (clean S) := by
  unfold clean
  infer_instance

theorem pattern_clean (k : Fin 9) : clean (pattern k) := by
  fin_cases k <;> decide

theorem clean_subset {S T : Finset Symbol} (h : T ⊆ S) (hs : clean S) : clean T := by
  intro i hi
  obtain ⟨u,v,hh⟩ := hs i (h hi)
  exact ⟨u,v,fun j hj => hh j (h hj)⟩

theorem contained_clean {S : Finset Symbol} (h : ∃ k, S ⊆ pattern k) : clean S := by
  obtain ⟨k,hk⟩ := h
  exact clean_subset hk (pattern_clean k)

/-- Complete finite classification of the nine inclusion-maximal clean
patterns. -/
theorem clean_iff (S : Finset Symbol) : clean S ↔ ∃ k : Fin 9, S ⊆ pattern k := by
  have h : ∀ S : Finset Symbol, clean S ↔ ∃ k : Fin 9, S ⊆ pattern k := by decide
  exact h S

theorem pattern_subset_iff (i j : Fin 9) : pattern i ⊆ pattern j ↔ i=j := by
  fin_cases i <;> fin_cases j <;> decide

theorem maximal_clean_iff (S : Finset Symbol) :
    (clean S ∧ ∀ T : Finset Symbol, clean T → S ⊆ T → T=S) ↔
      ∃ k : Fin 9, S=pattern k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (clean_iff S).mp h.1
    exact ⟨k,(h.2 _ (pattern_clean k) hk).symm⟩
  · rintro ⟨k,rfl⟩
    refine ⟨pattern_clean k,?_⟩
    intro T ht hkt
    obtain ⟨j,hj⟩ := (clean_iff T).mp ht
    have eq := (pattern_subset_iff k j).mp (fun _ hx => hj (hkt hx))
    subst j
    exact Finset.Subset.antisymm hj hkt

def canon : Action → Action
  | .send b => .send b
  | .listen _ => .listen false

def symbolOf : Action → Action → Symbol
  | .send false, .send false => 0
  | .send false, .send true => 1
  | .send true, .send false => 2
  | .send true, .send true => 3
  | .send false, .listen _ => 4
  | .send true, .listen _ => 5
  | .listen _, .send false => 6
  | .listen _, .send true => 7
  | .listen _, .listen _ => 8

theorem symbol_a (a b : Action) : aAct (symbolOf a b) = canon a := by
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> rfl

theorem symbol_b (a b : Action) : bAct (symbolOf a b) = canon b := by
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> rfl

theorem possible_canon (a b : Action) (v : Bool) :
    possible (canon a) (canon b) v = possible a b v := by
  cases a <;> cases b <;> rfl

theorem possible_iff (a b : Action) (v : Bool) :
    possible a b v = true ↔ ∃ z : Bool, rawReceipt a b z = v := by
  constructor
  · intro h
    unfold possible at h
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨z,h⟩
    cases z <;> simp [possible,h]

theorem cleanAt_of_symbols (p : Protocol I (d+1)) (e : J → I)
    (t : Fin (d+1)) (S : Finset Symbol) (hs : clean S)
    (hm : ∀ j, symbolOf (p.alice (e j) t) (p.bob (e j) t) ∈ S) :
    ∃ u v, CleanAt p e t u v := by
  have hx (i : J) : ∃ u v : Bool, ∀ j : J,
      (∃ z, rawReceipt (p.alice (e i) t) (p.bob (e j) t) z=u) ∧
      (∃ z, rawReceipt (p.bob (e i) t) (p.alice (e j) t) z=v) := by
    obtain ⟨u,v,h⟩ := hs _ (hm i)
    refine ⟨u,v,?_⟩
    intro j
    obtain ⟨ha,hb⟩ := h _ (hm j)
    rw [symbol_a,symbol_b,possible_canon] at ha
    rw [symbol_b,symbol_a,possible_canon] at hb
    exact ⟨(possible_iff _ _ _).mp ha,(possible_iff _ _ _).mp hb⟩
  choose u v hv using hx
  exact ⟨u,v,fun i j=>⟨(hv i j).1,(hv j i).2⟩⟩

/-- Exactly the actual fixed-receipt-deletable supports, including
diagonal simultaneous listening and arbitrary encoded expected bits. -/
theorem actual_clean_iff_pattern [Fintype J] (p : Protocol I (d+1))
    (e : J → I) (t : Fin (d+1)) :
    (∃ u v : J → Bool, CleanAt p e t u v) ↔
      ∃ k : Fin 9, ∀ j : J, symbolOf (p.alice (e j) t) (p.bob (e j) t) ∈ pattern k := by
  let f : J → Symbol := fun j => symbolOf (p.alice (e j) t) (p.bob (e j) t)
  let S : Finset Symbol := Finset.univ.image f
  have hf (j : J) : f j ∈ S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  constructor
  · rintro ⟨u,v,h⟩
    have hc : clean S := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      refine ⟨u a,v a,?_⟩
      intro j hj
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
      change possible (aAct (symbolOf _ _)) (bAct (symbolOf _ _)) _ = true ∧
        possible (bAct (symbolOf _ _)) (aAct (symbolOf _ _)) _ = true
      simp only [symbol_a,symbol_b,possible_canon]
      exact ⟨(possible_iff _ _ _).mpr (h a b).1,(possible_iff _ _ _).mpr (h b a).2⟩
    obtain ⟨k,hk⟩ := (clean_iff S).mp hc
    exact ⟨k,fun j=>hk (hf j)⟩
  · rintro ⟨k,hk⟩
    exact cleanAt_of_symbols p e t _ (pattern_clean k) hk

/-- Clean pattern deletion for the actual physical action table and arbitrary
whole-transcript Boolean predicates, not exact receipt checks. -/
theorem pattern_delete (p : Protocol I (d+1)) (e : J → I)
    (he : Function.Injective e) (t : Fin (d+1)) (k : Fin 9)
    (hm : ∀ j, symbolOf (p.alice (e j) t) (p.bob (e j) t) ∈ pattern k)
    (P Q : I → (Fin (d+1) → Bool) → Bool) (R : I → I → Bool)
    (h : BooleanProtocolValid p P Q R) :
    ∃ P' Q', BooleanProtocolValid (deleteProtocol p e t) P' Q'
      (fun i j => R (e i) (e j)) := by
  obtain ⟨u,v,huv⟩ := cleanAt_of_symbols p e t _ (pattern_clean k) hm
  exact ⟨_,_,delete_valid p e he t u v huv P Q R h⟩

/-- Integer cycle profile under equal doubled star counts and triangle caps.
Each weight m-r_i counts the five-cycle missing rim i. -/
theorem cycle_profile (m s0 s1 s2 s3 r0 r1 r2 r3 : ℕ)
    (hs : s0+s1+s2+s3=2*m)
    (h0 : s0+r3+r0=2*m) (h1 : s1+r0+r1=2*m)
    (h2 : s2+r1+r2=2*m) (h3 : s3+r2+r3=2*m)
    (ht0 : s0+s1+r0≤2*m) (ht1 : s1+s2+r1≤2*m)
    (ht2 : s2+s3+r2≤2*m) (ht3 : s3+s0+r3≤2*m) :
    r0≤m ∧ r1≤m ∧ r2≤m ∧ r3≤m ∧
    (m-r0)+(m-r1)+(m-r2)+(m-r3)=m ∧
    s0=(m-r3)+(m-r0) ∧ s1=(m-r0)+(m-r1) ∧
    s2=(m-r1)+(m-r2) ∧ s3=(m-r2)+(m-r3) := by
  omega

theorem cycle_profile_iff (m s0 s1 s2 s3 r0 r1 r2 r3 : ℕ) :
    (s0+s1+s2+s3=2*m ∧
     s0+r3+r0=2*m ∧ s1+r0+r1=2*m ∧ s2+r1+r2=2*m ∧ s3+r2+r3=2*m ∧
     s0+s1+r0≤2*m ∧ s1+s2+r1≤2*m ∧ s2+s3+r2≤2*m ∧ s3+s0+r3≤2*m) ↔
    ∃ x0 x1 x2 x3 : ℕ, x0+x1+x2+x3=m ∧
      r0+x0=m ∧ r1+x1=m ∧ r2+x2=m ∧ r3+x3=m ∧
      s0=x3+x0 ∧ s1=x0+x1 ∧ s2=x1+x2 ∧ s3=x2+x3 := by
  constructor
  · rintro ⟨hs,h0,h1,h2,h3,t0,t1,t2,t3⟩
    obtain ⟨hr0,hr1,hr2,hr3,hx,e0,e1,e2,e3⟩ :=
      cycle_profile m s0 s1 s2 s3 r0 r1 r2 r3 hs h0 h1 h2 h3 t0 t1 t2 t3
    exact ⟨m-r0,m-r1,m-r2,m-r3,hx,by omega,by omega,by omega,by omega,e0,e1,e2,e3⟩
  · rintro ⟨x0,x1,x2,x3,hx,h0,h1,h2,h3,e0,e1,e2,e3⟩
    omega

theorem absent_rim_profile (m s0 s1 s2 s3 r0 r1 r2 r3 : ℕ)
    (h : ∃ x0 x1 x2 x3 : ℕ, x0+x1+x2+x3=m ∧
      r0+x0=m ∧ r1+x1=m ∧ r2+x2=m ∧ r3+x3=m ∧
      s0=x3+x0 ∧ s1=x0+x1 ∧ s2=x1+x2 ∧ s3=x2+x3) :
    (r0=0 → r1=m ∧ r2=m ∧ r3=m ∧ s0=m ∧ s1=m ∧ s2=0 ∧ s3=0) ∧
    (r1=0 → r0=m ∧ r2=m ∧ r3=m ∧ s1=m ∧ s2=m ∧ s0=0 ∧ s3=0) ∧
    (r2=0 → r0=m ∧ r1=m ∧ r3=m ∧ s2=m ∧ s3=m ∧ s0=0 ∧ s1=0) ∧
    (r3=0 → r0=m ∧ r1=m ∧ r2=m ∧ s3=m ∧ s0=m ∧ s1=0 ∧ s2=0) := by
  obtain ⟨x0,x1,x2,x3,hx,h0,h1,h2,h3,e0,e1,e2,e3⟩ := h
  omega

def symbolMass [Fintype J] (f : J → Symbol) (i : Symbol) : ℕ :=
  ∑ j, if f j=i then 1 else 0

def patternMass [Fintype J] (f : J → Symbol) (k : Fin 9) : ℕ :=
  ∑ j, if f j∈pattern k then 1 else 0

theorem pattern_mass_sum [Fintype J] (f : J → Symbol) (k : Fin 9) :
    patternMass f k=∑ i∈pattern k,symbolMass f i := by
  unfold patternMass symbolMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq]

/-- Actual symbol marginal count decomposition. The doubled-star and
triangle-cap premises are the written arbitrary-predicate capacity
hypotheses; this theorem is their exact finite count consequence. -/
theorem marginal_cycle_profile [Fintype J] (f : J → Symbol) (m : ℕ)
    (hL : ∀ j, f j≠8)
    (hs : patternMass f 0=2*m)
    (h0 : patternMass f 1=2*m) (h1 : patternMass f 2=2*m)
    (h2 : patternMass f 4=2*m) (h3 : patternMass f 3=2*m)
    (ht0 : patternMass f 5≤2*m) (ht1 : patternMass f 8≤2*m)
    (ht2 : patternMass f 6≤2*m) (ht3 : patternMass f 7≤2*m) :
    ∃ x0 x1 x2 x3 : ℕ, x0+x1+x2+x3=m ∧
      symbolMass f 4+x0=m ∧ symbolMass f 7+x1=m ∧
      symbolMass f 5+x2=m ∧ symbolMass f 6+x3=m ∧
      symbolMass f 0=x3+x0 ∧ symbolMass f 1=x0+x1 ∧
      symbolMass f 3=x1+x2 ∧ symbolMass f 2=x2+x3 := by
  have hz : symbolMass f 8=0 := by simp [symbolMass,hL]
  have e0 : patternMass f 0=symbolMass f 0+symbolMass f 1+symbolMass f 3+symbolMass f 2 := by
    rw [pattern_mass_sum]
    simp [pattern,Finset.sum_insert,add_comm,add_left_comm,add_assoc]
  have e1 : patternMass f 1=symbolMass f 0+symbolMass f 6+symbolMass f 4 := by
    rw [pattern_mass_sum]
    simp [pattern,hz,Finset.sum_insert,add_comm,add_left_comm]
  have e2 : patternMass f 2=symbolMass f 1+symbolMass f 4+symbolMass f 7 := by
    rw [pattern_mass_sum]
    simp [pattern,hz,Finset.sum_insert,add_comm,add_assoc]
  have e3 : patternMass f 4=symbolMass f 3+symbolMass f 7+symbolMass f 5 := by
    rw [pattern_mass_sum]
    simp [pattern,hz,Finset.sum_insert,add_comm,add_left_comm]
  have e4 : patternMass f 3=symbolMass f 2+symbolMass f 5+symbolMass f 6 := by
    rw [pattern_mass_sum]
    simp [pattern,hz,Finset.sum_insert,add_comm,add_assoc]
  have e5 : patternMass f 5=symbolMass f 0+symbolMass f 1+symbolMass f 4 := by
    rw [pattern_mass_sum]
    simp [pattern,Finset.sum_insert,add_assoc]
  have e6 : patternMass f 8=symbolMass f 1+symbolMass f 3+symbolMass f 7 := by
    rw [pattern_mass_sum]
    simp [pattern,Finset.sum_insert,add_assoc]
  have e7 : patternMass f 6=symbolMass f 3+symbolMass f 2+symbolMass f 5 := by
    rw [pattern_mass_sum]
    simp [pattern,Finset.sum_insert,add_comm,add_assoc]
  have e8 : patternMass f 7=symbolMass f 2+symbolMass f 0+symbolMass f 6 := by
    rw [pattern_mass_sum]
    simp [pattern,Finset.sum_insert,add_comm,add_assoc]
  apply (cycle_profile_iff m (symbolMass f 0) (symbolMass f 1) (symbolMass f 3)
    (symbolMass f 2) (symbolMass f 4) (symbolMass f 7) (symbolMass f 5) (symbolMass f 6)).mp
  omega

end D5.S0.Computability.FixedAction.FixedActionCleanDeletion
