/- GID: D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ObserverDenumerantCompletion
   mirror-E: none(waiver:finite-observer-denumerant-universality)
   anchors: []
   utility: none
   digest: Actual disjoint orbit family completion bijection and universal finite-group denumerant realization. -/
import D5.S3.Combinatorics.Probability.ShearObserverGroup
import D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.ObserverDenumerantCompletion

open Finset
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
open D5.S3.Combinatorics.Probability.SingletonRowOrderHoles
open D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion
open D5.S3.Combinatorics.Probability.ShearObserverGroup

noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type*} [Fintype ι]

def orbitFamilyPotential (h : G) (u : ι → G) (z : ι → ℤ) : G → ℤ :=
  fun y => ∑ i : ι, if y∈orbitSupport h h (u i) then z i else 0

def orbitFamilyColumn (h : G) (u : ι → G) (k : ℕ) : G → ℤ :=
  orbitFamilyPotential h u (fun _ => (k:ℤ))

def FamilyDisjoint (h : G) (u : ι → G) : Prop :=
  ∀ i j,i≠j → Disjoint (orbitSupport h h (u i)) (orbitSupport h h (u j))

theorem orbitFamily_at (h : G) (u : ι → G) (z : ι → ℤ)
    (hd : FamilyDisjoint h u) (i : ι) (y : G)
    (hy : y∈orbitSupport h h (u i)) :
    orbitFamilyPotential h u z y=z i := by
  classical
  unfold orbitFamilyPotential
  rw [Finset.sum_eq_single i]
  · simp [hy]
  · intro j _ hne
    have hnot : y∉orbitSupport h h (u j) := by
      intro hmem
      exact Finset.disjoint_left.mp (hd j i hne) hmem hy
    simp [hnot]
  · simp

theorem orbitFamily_outside (h : G) (u : ι → G) (z : ι → ℤ)
    (y : G) (hy : ∀ i,y∉orbitSupport h h (u i)) :
    orbitFamilyPotential h u z y=0 := by
  unfold orbitFamilyPotential
  apply Finset.sum_eq_zero
  intro i _
  simp [hy i]

theorem orbitFamily_at_anchor (h : G) (u : ι → G) (z : ι → ℤ)
    (hd : FamilyDisjoint h u) (i : ι) :
    orbitFamilyPotential h u z (u i)=z i :=
  orbitFamily_at h u z hd i (u i)
    ((mem_orbitSupport _ _ _ _).mpr (Relation.EqvGen.refl _))

theorem orbitFamily_left (h : G) (u : ι → G) (z : ι → ℤ) (y : G) :
    orbitFamilyPotential h u z (h*y)=orbitFamilyPotential h u z y := by
  unfold orbitFamilyPotential
  apply Finset.sum_congr rfl
  intro i _
  have he : h*y∈orbitSupport h h (u i) ↔ y∈orbitSupport h h (u i) := by
    rw [mem_orbitSupport,mem_orbitSupport,orbit_left_iff]
  simp [he]

theorem orbitFamily_right (h : G) (u : ι → G) (z : ι → ℤ) (y : G) :
    orbitFamilyPotential h u z (y*h)=orbitFamilyPotential h u z y := by
  unfold orbitFamilyPotential
  apply Finset.sum_congr rfl
  intro i _
  have he : y*h∈orbitSupport h h (u i) ↔ y∈orbitSupport h h (u i) := by
    rw [mem_orbitSupport,mem_orbitSupport,orbit_right_iff]
  simp [he]

theorem orbitFamily_mass (h : G) (u : ι → G) (z : ι → ℤ) :
    mass (orbitFamilyPotential h u z)=
      ∑ i : ι, ((orbitSupport h h (u i)).card:ℤ)*z i := by
  classical
  unfold mass orbitFamilyPotential
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_filter]
  have he : (Finset.univ.filter (fun y : G => y∈orbitSupport h h (u i)))=
      orbitSupport h h (u i) := by ext y; simp
  rw [he]
  simp

theorem orbitFamily_cap (h : G) (u : ι → G) (k : ℕ) (z : ι → ℤ)
    (hd : FamilyDisjoint h u) (hz : ∀ i,0≤z i ∧ z i≤(k:ℤ)) :
    ∀ y,0≤orbitFamilyPotential h u z y ∧
      orbitFamilyPotential h u z y≤orbitFamilyColumn h u k y := by
  classical
  intro y
  by_cases he : ∃ i,y∈orbitSupport h h (u i)
  · obtain ⟨i,hi⟩ := he
    rw [orbitFamily_at h u z hd i y hi]
    unfold orbitFamilyColumn
    rw [orbitFamily_at h u (fun _ => (k:ℤ)) hd i y hi]
    exact hz i
  · have hh (i : ι) : y∉orbitSupport h h (u i) := fun hi => he ⟨i,hi⟩
    rw [orbitFamily_outside h u z y hh]
    unfold orbitFamilyColumn
    rw [orbitFamily_outside h u (fun _ => (k:ℤ)) y hh]
    simp

omit [Fintype G] [DecidableEq G] in
theorem int_shift_orbit_constant (h : G) (q : G → ℤ)
    (hl : ∀ y,q (h*y)=q y) (hr : ∀ y,q (y*h)=q y)
    (u v : G) (hov : ShiftOrbit h h u v) : q v=q u := by
  unfold ShiftOrbit at hov
  induction hov with
  | rel a b hab =>
    rcases hab with rfl|rfl
    · exact hl a
    · exact hr a
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem orbitFamily_reconstruct (h : G) (u : ι → G) (k : ℕ)
    (hd : FamilyDisjoint h u) (q : G → ℤ)
    (hcap : ∀ y,0≤q y ∧ q y≤orbitFamilyColumn h u k y)
    (hl : ∀ y,q (h*y)=q y) (hr : ∀ y,q (y*h)=q y) :
    q=orbitFamilyPotential h u (fun i => q (u i)) := by
  classical
  funext y
  by_cases he : ∃ i,y∈orbitSupport h h (u i)
  · obtain ⟨i,hi⟩ := he
    rw [orbitFamily_at h u (fun i => q (u i)) hd i y hi]
    exact int_shift_orbit_constant h q hl hr (u i) y ((mem_orbitSupport _ _ _ _).mp hi)
  · have hh (i : ι) : y∉orbitSupport h h (u i) := fun hi => he ⟨i,hi⟩
    rw [orbitFamily_outside h u (fun i => q (u i)) y hh]
    have hc := hcap y
    unfold orbitFamilyColumn at hc
    rw [orbitFamily_outside h u (fun _ => (k:ℤ)) y hh] at hc
    omega

omit [Fintype G] [DecidableEq G] in
theorem baseline_word_equations_iff (h : G) (b q : G → ℤ) :
    IntWordEquations 1 h b b b q ↔ (∀ y,q (h*y)=q y) ∧ (∀ y,q (y*h)=q y) := by
  unfold IntWordEquations
  simp only [one_mul,mul_one,inv_one,sub_self,sub_eq_zero]
  exact ⟨fun hh=>⟨fun y => (hh.1 y).symm,fun y => (hh.2 y).symm⟩,
    fun hh=>⟨fun y => (hh.1 y).symm,fun y => (hh.2 y).symm⟩⟩

theorem orbitFamily_word_equations (h : G) (u : ι → G) (k : ℕ) (z : ι → ℤ) :
    IntWordEquations 1 h (orbitFamilyColumn h u k) (orbitFamilyColumn h u k)
      (orbitFamilyColumn h u k) (orbitFamilyPotential h u z) :=
  (baseline_word_equations_iff _ _ _).mpr
    ⟨orbitFamily_left h u z,orbitFamily_right h u z⟩

/-- The integer coin fibre, with no redundant upper bound. -/
def IntDenumerant (d : ι → ℕ) (k : ℕ) :=
  {z : ι → ℤ // (∀ i,0≤z i) ∧ (∑ i : ι,(d i:ℤ)*z i)=(k:ℤ)}

def NatDenumerant (d : ι → ℕ) (k : ℕ) :=
  {z : ι → ℕ // (∑ i : ι,d i*z i)=k}

def denumerantNatEquiv (d : ι → ℕ) (k : ℕ) :
    NatDenumerant d k ≃ IntDenumerant d k where
  toFun z := ⟨fun i => (z.val i:ℤ),fun _ => Int.natCast_nonneg _,by
    have hh := congrArg (fun a : ℕ => (a:ℤ)) z.property
    push_cast at hh
    exact hh⟩
  invFun z := ⟨fun i => (z.val i).toNat,by
    have he : ∀ i,((z.val i).toNat:ℤ)=z.val i := fun i => Int.toNat_of_nonneg (z.property.1 i)
    have hh : ((∑ i : ι,d i*(z.val i).toNat:ℕ):ℤ)=(k:ℤ) := by
      push_cast
      simp_rw [he]
      exact z.property.2
    exact_mod_cast hh⟩
  left_inv z := by apply Subtype.ext; funext i; simp
  right_inv z := by
    apply Subtype.ext
    funext i
    exact Int.toNat_of_nonneg (z.property.1 i)

theorem intDenumerant_bound (d : ι → ℕ) (k : ℕ)
    (hd : ∀ i,0<d i) (z : IntDenumerant d k) :
    ∀ i,0≤z.val i ∧ z.val i≤(k:ℤ) := by
  classical
  intro i
  have hle : (d i:ℤ)*z.val i≤∑ j : ι,(d j:ℤ)*z.val j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (Int.natCast_nonneg _) (z.property.1 j)) (mem_univ i)
  rw [z.property.2] at hle
  have hd' : (1:ℤ)≤d i := by exact_mod_cast hd i
  have hh : z.val i≤(d i:ℤ)*z.val i := by
    simpa using mul_le_mul_of_nonneg_right hd' (z.property.1 i)
  exact ⟨z.property.1 i,hh.trans hle⟩

/-- Literal actual positive table fibre for the family target at dilation k. -/
def FamilyCompletion (h : G) (u : ι → G) (n k : ℕ) :=
  {w : G × G → ℤ // (∀ p,0≤w p) ∧
    ActualReads w (weightedInput 1 h (orbitFamilyColumn h u k) ((k:ℤ)*(n:ℤ)))
      (orbitFamilyColumn h u k) (orbitFamilyColumn h u k) (orbitFamilyColumn h u k)}

/-- Actual integer law is uniquely reconstructed from its rotor row. -/
theorem positive_baseline_decompose (h : G) (b : G → ℤ) (r : ℤ)
    (hne : h≠1) (w : G × G → ℤ) (hw : ∀ p,0≤w p)
    (ha : ActualReads w (weightedInput 1 h b r) b b b) :
    let q : G → ℤ := fun y => w (h,y)
    (∀ y,0≤q y ∧ q y≤b y) ∧ mass q=r ∧
      IntWordEquations 1 h b b b q ∧ w=weightedIntLaw 1 h b q := by
  dsimp
  have ea : left w=weightedInput 1 h b r := by funext z; rw [←face4_zero]; exact ha.1 z
  have eb : right w=b := by funext z; rw [←face4_one]; exact ha.2.1 z
  have ec : product w=b := by funext z; rw [←face4_two]; exact ha.2.2.1 z
  have ed : reverseProduct w=b := by funext z; rw [←face4_three]; exact ha.2.2.2 z
  have hv (p : G × G) : 0≤castLaw w p := by unfold castLaw; exact_mod_cast hw p
  have e₁ : realPush Prod.fst (castLaw w)=castTable (weightedInput 1 h b r) := by rw [real_cast_left,ea]; rfl
  have e₂ : realPush Prod.snd (castLaw w)=castTable b := by rw [real_cast_right,eb]; rfl
  obtain ⟨f,hcap,ht,he⟩ := weighted_decompose 1 h b r hne (castLaw w) hv e₁ e₂
  let q : G → ℤ := fun y => w (h,y)
  have hq : f=castTable q := by
    funext y
    have e := congrFun he (h,y)
    simp [castLaw,singletonLaw,rowReal,hne] at e
    exact e.symm
  rw [hq] at hcap ht he
  have e₃ : realPush (fun p : G × G => p.1*p.2) (singletonLaw 1 h b (castTable q))=castTable b := by
    rw [←he,real_cast_forward,ec]; rfl
  have e₄ : realPush (fun p : G × G => p.2*p.1) (singletonLaw 1 h b (castTable q))=castTable b := by
    rw [←he,real_cast_reverse,ed]; rfl
  have hwords := (casts_word_equations_iff 1 h b b b q).mp ((real_words_iff 1 h b b b _).mp ⟨e₃,e₄⟩)
  have hcast : castLaw w=castLaw (weightedIntLaw 1 h b q) :=
    he.trans (weighted_cast_intLaw 1 h b q).symm
  refine ⟨?_,?_,hwords,?_⟩
  · intro y
    obtain ⟨a,c⟩ := hcap y
    unfold castTable at a c
    exact ⟨by exact_mod_cast a,by exact_mod_cast c⟩
  · unfold mass castTable at *
    exact_mod_cast ht
  · funext p
    have heq := congrFun hcast p
    change (w p:ℝ)=(weightedIntLaw 1 h b q p:ℝ) at heq
    exact_mod_cast heq

theorem weighted_rotor_row (h : G) (hne : h≠1) (b q : G → ℤ) (y : G) :
    weightedIntLaw 1 h b q (h,y)=q y := by
  unfold weightedIntLaw
  simp [rowTable_eval,hne]

/-- Actual forward and reverse feasibility of an invariant integer potential. -/
theorem weighted_baseline_reads (h : G) (b q : G → ℤ)
    (hw : IntWordEquations 1 h b b b q) :
    ActualReads (weightedIntLaw 1 h b q) (weightedInput 1 h b (mass q)) b b b := by
  obtain ⟨hf,hr⟩ := intLaw_words_of_equations 1 h b b b q hw
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · rw [face4_zero,weighted_intLaw_left]
  · rw [face4_one,weighted_intLaw_right]
  · rw [face4_two,hf]
  · rw [face4_three,hr]

/-- The exact actual positive fibre and the integer denomination equation are
bijective, not merely equivalent as nonempty sets. -/
def intDenumerantEquiv (h : G) (u : ι → G) (d : ι → ℕ) (n k : ℕ)
    (hne : h≠1) (hn : 0<n) (hd : ∀ i,0<d i)
    (hdis : FamilyDisjoint h u) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    IntDenumerant d k ≃ FamilyCompletion h u n k where
  toFun z := by
    let b := orbitFamilyColumn h u k
    let q := orbitFamilyPotential h u z.val
    have hmass : mass q=(k:ℤ)*(n:ℤ) := by
      unfold q
      rw [orbitFamily_mass]
      simp_rw [hc,Nat.cast_mul]
      have he : (∑ i : ι,(n:ℤ)*(d i:ℤ)*z.val i)=(n:ℤ)*∑ i : ι,(d i:ℤ)*z.val i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [he,z.property.2,mul_comm]
    have hcap := orbitFamily_cap h u k z.val hdis (intDenumerant_bound d k hd z)
    have hw := orbitFamily_word_equations h u k z.val
    refine ⟨weightedIntLaw 1 h b q,weighted_intLaw_nonnegative 1 h b q hcap,?_⟩
    have hh := weighted_baseline_reads h b q hw
    rwa [hmass] at hh
  invFun w := by
    let b := orbitFamilyColumn h u k
    let q : G → ℤ := fun y => w.val (h,y)
    let z : ι → ℤ := fun i => q (u i)
    have hh := positive_baseline_decompose h b ((k:ℤ)*(n:ℤ)) hne w.val w.property.1 w.property.2
    change (∀ y,0≤q y ∧ q y≤b y) ∧ mass q=(k:ℤ)*(n:ℤ) ∧
      IntWordEquations 1 h b b b q ∧ w.val=weightedIntLaw 1 h b q at hh
    have hinv := (baseline_word_equations_iff h b q).mp hh.2.2.1
    have he : q=orbitFamilyPotential h u z :=
      orbitFamily_reconstruct h u k hdis q hh.1 hinv.1 hinv.2
    have hsum := hh.2.1
    rw [he,orbitFamily_mass] at hsum
    simp_rw [hc,Nat.cast_mul] at hsum
    have heq : (∑ i : ι,(n:ℤ)*(d i:ℤ)*z i)=(n:ℤ)*∑ i : ι,(d i:ℤ)*z i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [heq] at hsum
    refine ⟨z,fun i => (hh.1 (u i)).1,?_⟩
    have hn' : (n:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    apply mul_left_cancel₀ hn'
    simpa [mul_comm] using hsum
  left_inv z := by
    apply Subtype.ext
    funext i
    change weightedIntLaw 1 h (orbitFamilyColumn h u k) (orbitFamilyPotential h u z.val) (h,u i)=z.val i
    rw [weighted_rotor_row h hne,orbitFamily_at_anchor h u z.val hdis i]
  right_inv w := by
    apply Subtype.ext
    let b := orbitFamilyColumn h u k
    let q : G → ℤ := fun y => w.val (h,y)
    let z : ι → ℤ := fun i => q (u i)
    have hh := positive_baseline_decompose h b ((k:ℤ)*(n:ℤ)) hne w.val w.property.1 w.property.2
    change (∀ y,0≤q y ∧ q y≤b y) ∧ mass q=(k:ℤ)*(n:ℤ) ∧
      IntWordEquations 1 h b b b q ∧ w.val=weightedIntLaw 1 h b q at hh
    have hinv := (baseline_word_equations_iff h b q).mp hh.2.2.1
    have he : q=orbitFamilyPotential h u z :=
      orbitFamily_reconstruct h u k hdis q hh.1 hinv.1 hinv.2
    change weightedIntLaw 1 h b (orbitFamilyPotential h u z)=w.val
    rw [←he,←hh.2.2.2]

def natDenumerantEquiv (h : G) (u : ι → G) (d : ι → ℕ) (n k : ℕ)
    (hne : h≠1) (hn : 0<n) (hd : ∀ i,0<d i)
    (hdis : FamilyDisjoint h u) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    NatDenumerant d k ≃ FamilyCompletion h u n k :=
  (denumerantNatEquiv d k).trans (intDenumerantEquiv h u d n k hne hn hd hdis hc)

theorem actual_positive_iff_denumerant (h : G) (u : ι → G) (d : ι → ℕ) (n k : ℕ)
    (hne : h≠1) (hn : 0<n) (hd : ∀ i,0<d i)
    (hdis : FamilyDisjoint h u) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    PositiveFeasible
      (weightedInput 1 h (orbitFamilyColumn h u k) ((k:ℤ)*(n:ℤ)))
      (orbitFamilyColumn h u k) (orbitFamilyColumn h u k) (orbitFamilyColumn h u k) ↔
        ∃ z : ι → ℕ,(∑ i : ι,d i*z i)=k := by
  let E := natDenumerantEquiv h u d n k hne hn hd hdis hc
  constructor
  · rintro ⟨w,hw,hr⟩
    let z := E.symm ⟨w,hw,hr⟩
    exact ⟨z.val,z.property⟩
  · rintro ⟨z,hz⟩
    let w := E ⟨z,hz⟩
    exact ⟨w.val,w.property.1,w.property.2⟩

theorem natDenumerant_bound (d : ι → ℕ) (k : ℕ)
    (hd : ∀ i,0<d i) (z : NatDenumerant d k) (i : ι) : z.val i≤k := by
  have h := (intDenumerant_bound d k hd (denumerantNatEquiv d k z) i).2
  change (z.val i:ℤ)≤(k:ℤ) at h
  exact_mod_cast h

theorem finite_natDenumerant (d : ι → ℕ) (k : ℕ)
    (hd : ∀ i,0<d i) : Finite (NatDenumerant d k) := by
  let f : NatDenumerant d k → (ι → Fin (k+1)) :=
    fun z i => ⟨z.val i,Nat.lt_succ_of_le (natDenumerant_bound d k hd z i)⟩
  apply Finite.of_injective f
  intro a b he
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun he i)

theorem actual_completion_card_denumerant (h : G) (u : ι → G) (d : ι → ℕ) (n k : ℕ)
    (hne : h≠1) (hn : 0<n) (hd : ∀ i,0<d i)
    (hdis : FamilyDisjoint h u) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    Nat.card (FamilyCompletion h u n k)=Nat.card (NatDenumerant d k) :=
  Nat.card_congr (natDenumerantEquiv h u d n k hne hn hd hdis hc).symm

theorem orbitFamilyColumn_scale (h : G) (u : ι → G) (k : ℕ) :
    orbitFamilyColumn h u k=k • orbitFamilyColumn h u 1 := by
  funext y
  unfold orbitFamilyColumn orbitFamilyPotential
  change (∑ i : ι,if y∈orbitSupport h h (u i) then (k:ℤ) else 0)=
    (k:ℤ)*∑ i : ι,if y∈orbitSupport h h (u i) then (1:ℤ) else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem orbitFamilyColumn_mass (h : G) (u : ι → G) (d : ι → ℕ) (n k : ℕ)
    (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    mass (orbitFamilyColumn h u k)=(k:ℤ)*(n:ℤ)*∑ i : ι,(d i:ℤ) := by
  unfold orbitFamilyColumn
  rw [orbitFamily_mass,Finset.mul_sum]
  simp_rw [hc,Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The denominator family target at k is literally the k-fold dilation of
the integral target at 1, not a new family of unrelated targets. -/
theorem familyInput_scale (h : G) (u : ι → G) (n k : ℕ) :
    weightedInput 1 h (orbitFamilyColumn h u k) ((k:ℤ)*(n:ℤ))=
      k • weightedInput 1 h (orbitFamilyColumn h u 1) (n:ℤ) := by
  unfold weightedInput
  rw [orbitFamilyColumn_scale]
  have hm : mass (k • orbitFamilyColumn h u 1)=(k:ℤ)*mass (orbitFamilyColumn h u 1) := by
    unfold mass
    change (∑ y : G,(k:ℤ)*orbitFamilyColumn h u 1 y)=(k:ℤ)*∑ y : G,orbitFamilyColumn h u 1 y
    rw [Finset.mul_sum]
  rw [hm]
  funext y
  change ((k:ℤ)*mass (orbitFamilyColumn h u 1)-(k:ℤ)*(n:ℤ))*delta 1 y+
    ((k:ℤ)*(n:ℤ))*delta (1*h) y=(k:ℤ)*((mass (orbitFamilyColumn h u 1)-(n:ℤ))*delta 1 y+
      (n:ℤ)*delta (1*h) y)
  ring

/-- A nonempty denomination family always has a real nonnegative base law.
The uniform transfer is distributed across every selected orbit. -/
theorem actual_base_real (h : G) (u : ι → G) (d : ι → ℕ) (n : ℕ)
    [Nonempty ι] (hne : h≠1) (hd : ∀ i,0<d i) (_hdis : FamilyDisjoint h u)
    (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    RealFeasible (weightedInput 1 h (orbitFamilyColumn h u 1) (n:ℤ))
      (orbitFamilyColumn h u 1) (orbitFamilyColumn h u 1) (orbitFamilyColumn h u 1) := by
  classical
  let b := orbitFamilyColumn h u 1
  let D := ∑ i : ι,d i
  have hD : 0<D := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hh : d i≤D := Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    exact (hd i).trans_le hh
  have hD' : (0:ℝ)<(D:ℝ) := by exact_mod_cast hD
  let f : G → ℝ := fun y => (b y:ℝ)/(D:ℝ)
  have hb (y : G) : 0≤b y := by
    unfold b orbitFamilyColumn orbitFamilyPotential
    apply Finset.sum_nonneg
    intro i _
    split <;> norm_num
  apply (weighted_real_iff 1 h b b b (n:ℤ) hne).mpr
  refine ⟨f,fun y => ?_,?_,?_,?_⟩
  · have h0 : 0≤(b y:ℝ) := by exact_mod_cast hb y
    have h1 : (1:ℝ)≤(D:ℝ) := by exact_mod_cast hD
    exact ⟨div_nonneg h0 hD'.le,div_le_self h0 h1⟩
  · have hm : (∑ y : G,(b y:ℝ))=(n:ℝ)*(D:ℝ) := by
      have hh := orbitFamilyColumn_mass h u d n 1 hc
      unfold b D
      unfold mass at hh
      exact_mod_cast (by simpa using hh)
    unfold f
    rw [←Finset.sum_div,hm]
    field_simp
    exact_mod_cast (rfl : n=n)
  · intro y
    unfold f
    have hh : b (h*y)=b y := orbitFamily_left h u (fun _ => 1) y
    simp only [one_mul]
    rw [hh]
    simp
  · intro y
    unfold f
    simp only [one_mul,inv_one,mul_one]
    have hh : b (y*h)=b y := orbitFamily_right h u (fun _ => 1) y
    rw [hh]
    simp

/-- The explicit shear construction realizes a finite positive denomination
list by one actual signed, real-feasible base target and exact table fibres at
every dilation. -/
theorem shear_denumerant_realization {N : ℕ} [NeZero N] [Nonempty ι]
    (hN : 1<N) (d : ι → ℕ) (hd : ∀ i,0<d i) (hdd : ∀ i,d i∣N)
    (hbound : ∀ i,Fintype.card ι≤N/(d i)) :
    ∃ u : ι → Shear N,
      SignedFeasible
        (weightedInput 1 (rotor : Shear N) (orbitFamilyColumn rotor u 1) (N:ℤ))
        (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) ∧
      RealFeasible
        (weightedInput 1 (rotor : Shear N) (orbitFamilyColumn rotor u 1) (N:ℤ))
        (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) ∧
      ∀ k : ℕ, Nonempty (NatDenumerant d k ≃ FamilyCompletion rotor u N k) := by
  obtain ⟨u,hc,hdis⟩ := exists_denomination_family d hd hdd hbound
  have hn : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hne : (rotor : Shear N)≠1 := rotor_ne_one hN
  refine ⟨u,?_,actual_base_real rotor u d N hne hd hdis hc,
    fun k => ⟨natDenumerantEquiv rotor u d N k hne hn hd hdis hc⟩⟩
  let b := orbitFamilyColumn rotor u 1
  obtain ⟨w,hw⟩ := rotor_signed_reference b
  change (left w,right w,product w,reverseProduct w)=_ at hw
  have ha := congrArg Prod.fst hw
  have hb := congrArg (fun x : FourTables (Shear N)=>x.2.1) hw
  have hc' := congrArg (fun x : FourTables (Shear N)=>x.2.2.1) hw
  have hd' := congrArg (fun x : FourTables (Shear N)=>x.2.2.2) hw
  refine ⟨w,fun z => ?_,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · rw [face4_zero]
    have hh := congrFun ha z
    simpa [weightedInput,b] using hh
  · rw [face4_one]
    exact congrFun hb z
  · rw [face4_two]
    exact congrFun hc' z
  · rw [face4_three]
    exact congrFun hd' z

def familyBaseTarget (h : G) (u : ι → G) (n : ℕ) : FourTables G :=
  (weightedInput 1 h (orbitFamilyColumn h u 1) (n:ℤ),
    orbitFamilyColumn h u 1,orbitFamilyColumn h u 1,orbitFamilyColumn h u 1)

def LiteralDilationFiber (t : FourTables G) (k : ℕ) :=
  {w : G × G → ℤ // (∀ p,0≤w p) ∧ observeFourHom w=k • t}

theorem family_four_scale (h : G) (u : ι → G) (n k : ℕ) :
    (weightedInput 1 h (orbitFamilyColumn h u k) ((k:ℤ)*(n:ℤ)),
      orbitFamilyColumn h u k,orbitFamilyColumn h u k,orbitFamilyColumn h u k) =
      k • familyBaseTarget h u n := by
  unfold familyBaseTarget
  rw [familyInput_scale h u n k,orbitFamilyColumn_scale h u k]
  rfl

theorem actualReads_observeFour (w : G × G → ℤ) (a b c d : G → ℤ) :
    ActualReads w a b c d ↔ observeFourHom w=(a,b,c,d) := by
  constructor
  · intro h
    have ha : left w=a := by funext y; rw [←face4_zero]; exact h.1 y
    have hb : right w=b := by funext y; rw [←face4_one]; exact h.2.1 y
    have hc : product w=c := by funext y; rw [←face4_two]; exact h.2.2.1 y
    have hd : reverseProduct w=d := by funext y; rw [←face4_three]; exact h.2.2.2 y
    change (left w,right w,product w,reverseProduct w)=_
    rw [ha,hb,hc,hd]
  · intro h
    change (left w,right w,product w,reverseProduct w)=_ at h
    have ha := congrArg Prod.fst h
    have hb := congrArg (fun x : FourTables G => x.2.1) h
    have hc := congrArg (fun x : FourTables G => x.2.2.1) h
    have hd := congrArg (fun x : FourTables G => x.2.2.2) h
    refine ⟨fun y => ?_,fun y => ?_,fun y => ?_,fun y => ?_⟩
    · rw [face4_zero]; exact congrFun ha y
    · rw [face4_one]; exact congrFun hb y
    · rw [face4_two]; exact congrFun hc y
    · rw [face4_three]; exact congrFun hd y

def familyDilationEquiv (h : G) (u : ι → G) (n k : ℕ) :
    FamilyCompletion h u n k ≃ LiteralDilationFiber (familyBaseTarget h u n) k where
  toFun w := ⟨w.val,w.property.1,
    (actualReads_observeFour _ _ _ _ _).mp w.property.2 |>.trans (family_four_scale h u n k)⟩
  invFun w := ⟨w.val,w.property.1,
    (actualReads_observeFour _ _ _ _ _).mpr (w.property.2.trans (family_four_scale h u n k).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem denumerant_one_iff (d : ι → ℕ) (hd : ∀ i,0<d i) :
    (∃ z : ι → ℕ,(∑ i : ι,d i*z i)=1) ↔ ∃ i,d i=1 := by
  classical
  constructor
  · rintro ⟨z,hz⟩
    have he : ∃ i,0<z i := by
      by_contra hh
      have hzero : ∀ i,z i=0 := by
        intro i
        by_contra he
        exact hh ⟨i,Nat.pos_of_ne_zero he⟩
      simp [hzero] at hz
    obtain ⟨i,hi⟩ := he
    have hle : d i*z i≤∑ j : ι,d j*z j :=
      Finset.single_le_sum (f:=fun j : ι => d j*z j) (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [hz] at hle
    have hh : d i≤d i*z i := by
      simpa using Nat.mul_le_mul_left (d i) (Nat.one_le_of_lt hi)
    refine ⟨i,?_⟩
    have hpos := hd i
    omega
  · rintro ⟨i,hi⟩
    let z (j : ι) : ℕ := if j=i then 1 else 0
    refine ⟨z,?_⟩
    rw [Finset.sum_eq_single i]
    · simp [z,hi]
    · intro j _ hne
      simp [z,hne]
    · simp

/-- Full unconditional finite-group realization of every positive finite
denomination list. The literal signed base, real base, every nonnegative
integer dilation fibre, cardinal and degree-one hole condition are explicit. -/
def ShearRealizes (N : ℕ) (hN : NeZero N) (d : ι → ℕ) : Prop := by
  letI := hN
  exact ∃ u : ι → Shear N,
    SignedFeasible
      (weightedInput 1 (rotor : Shear N) (orbitFamilyColumn rotor u 1) (N:ℤ))
      (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) ∧
    RealFeasible
      (weightedInput 1 (rotor : Shear N) (orbitFamilyColumn rotor u 1) (N:ℤ))
      (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) (orbitFamilyColumn rotor u 1) ∧
    (∀ k : ℕ, Nonempty (NatDenumerant d k ≃ LiteralDilationFiber (familyBaseTarget rotor u N) k)) ∧
    (∀ k : ℕ,Nat.card (LiteralDilationFiber (familyBaseTarget rotor u N) k)=Nat.card (NatDenumerant d k)) ∧
    ((Nonempty (LiteralDilationFiber (familyBaseTarget rotor u N) 1)) ↔ ∃ i,d i=1)

theorem universal_shear_denumerant [Nonempty ι] (d : ι → ℕ) (hd : ∀ i,0<d i) :
    ∃ (N : ℕ) (hN : NeZero N),1<N ∧ ShearRealizes N hN d := by
  obtain ⟨N,hN,hdata⟩ := exists_denominator_scale d hd
  let nz : NeZero N := ⟨by omega⟩
  obtain ⟨u,hs,hr,he⟩ := shear_denumerant_realization hN d hd (fun i => (hdata i).1) (fun i => (hdata i).2)
  refine ⟨N,nz,hN,u,hs,hr,?_,?_,?_⟩
  · intro k
    obtain ⟨E⟩ := he k
    exact ⟨E.trans (familyDilationEquiv rotor u N k)⟩
  · intro k
    obtain ⟨E⟩ := he k
    exact Nat.card_congr (E.trans (familyDilationEquiv rotor u N k)).symm
  · obtain ⟨E⟩ := he 1
    let F := E.trans (familyDilationEquiv rotor u N 1)
    rw [←F.nonempty_congr]
    change Nonempty (NatDenumerant d 1) ↔ ∃ i,d i=1
    constructor
    · rintro ⟨z⟩
      exact (denumerant_one_iff d hd).mp ⟨z.val,z.property⟩
    · intro h
      obtain ⟨z,hz⟩ := (denumerant_one_iff d hd).mpr h
      exact ⟨⟨z,hz⟩⟩

end
end D5.S3.Combinatorics.Probability.ObserverDenumerantCompletion
