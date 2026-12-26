/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ApproximateBudgetDeficiency
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ApproximateBudgetDeficiency
   mirror-E: none(waiver:literal-three-site-full-alphabet-deficiency)
   anchors: []
   utility: none
   digest: Exact two directional total variation deficiencies for actual split and joint observation laws. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.EqualExcessBudgetDecision

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ApproximateBudgetDeficiency
open EqualExcessBudgetDecision
noncomputable section
set_option autoImplicit false

abbrev U := Finset (Fin 3)

/-- Full output alphabet, including empty and invented labels. -/
def budgetTV (source target : Bool) (K : U→U→ℝ)
    (S : Latent (Fin 3)) : ℝ :=
  (∑ V, |(∑ U,budgetKernel source S U*K U V)-budgetKernel target S V|)/2

def budgetApprox (source target : Bool) (K : U→U→ℝ) (ε : ℝ) : Prop :=
  ∀ S : Latent (Fin 3),budgetTV source target K S≤ε

private def u0 : U := {0}
private def u1 : U := {1}
private def u2 : U := {2}
private def u01 : U := {0,1}
private def u02 : U := {0,2}
private def u12 : U := {1,2}
private def u012 : U := {0,1,2}

private theorem univ_subsets :
    (Finset.univ : Finset U)={∅,u0,u1,u2,u01,u02,u12,u012} := by decide

private theorem subset_cases (V : U) :
    V=∅ ∨ V=u0 ∨ V=u1 ∨ V=u2 ∨ V=u01 ∨ V=u02 ∨ V=u12 ∨ V=u012 := by
  have h : V∈({∅,u0,u1,u2,u01,u02,u12,u012}:Finset U) := by
    rw [←univ_subsets]
    exact Finset.mem_univ _
  simpa only [Finset.mem_insert,Finset.mem_singleton] using h

private def S0 : Latent (Fin 3) := ⟨u0,by decide⟩
private def S1 : Latent (Fin 3) := ⟨u1,by decide⟩
private def S2 : Latent (Fin 3) := ⟨u2,by decide⟩
private def S01 : Latent (Fin 3) := ⟨u01,by decide⟩
private def S02 : Latent (Fin 3) := ⟨u02,by decide⟩
private def S12 : Latent (Fin 3) := ⟨u12,by decide⟩
private def S012 : Latent (Fin 3) := ⟨u012,by decide⟩

private theorem latent_cases (S : Latent (Fin 3)) :
    S=S0 ∨ S=S1 ∨ S=S2 ∨ S=S01 ∨ S=S02 ∨ S=S12 ∨ S=S012 := by
  rcases subset_cases S.val with h|h|h|h|h|h|h|h
  · exact False.elim (S.property.ne_empty h)
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))))

private theorem budget_total (joint : Bool) (S : Latent (Fin 3)) :
    ∑ V,budgetKernel joint S V=1 := by
  rcases latent_cases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases joint <;>
    simp (disch := decide) only [univ_subsets,Finset.sum_insert,Finset.sum_singleton]
    <;> norm_num [budgetKernel,S0,S1,S2,S01,S02,S12,S012,
      u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Fin.forall_fin_succ]

private theorem event_bounds (source target : Bool) (K : U→U→ℝ)
    (hK : garbling K) {ε : ℝ} (H : budgetApprox source target K ε)
    (S : Latent (Fin 3)) (E : Finset U) :
    (∑ V∈E,budgetKernel target S V)-ε≤
      ∑ V∈E,∑ U,budgetKernel source S U*K U V ∧
    (∑ V∈E,∑ U,budgetKernel source S U*K U V)≤
      (∑ V∈E,budgetKernel target S V)+ε := by
  let f (V : U) := (∑ U,budgetKernel source S U*K U V)-budgetKernel target S V
  have hf : ∑ V,f V=0 := by
    unfold f
    rw [Finset.sum_sub_distrib,budget_total,Finset.sum_comm]
    simp_rw [←Finset.mul_sum,hK.2,mul_one]
    rw [budget_total,sub_self]
  have he := Finset.abs_sum_le_sum_abs f E
  have hc := Finset.abs_sum_le_sum_abs f (Finset.univ\E)
  have hz : (∑ V∈Finset.univ\E,f V)+(∑ V∈E,f V)=0 := by
    rw [Finset.sum_sdiff (Finset.subset_univ E),hf]
  have hneg : (∑ V∈Finset.univ\E,f V)=-(∑ V∈E,f V) := by linarith
  rw [hneg,abs_neg] at hc
  have ht := H S
  change (∑ V,|f V|)/2≤ε at ht
  have hparts : (∑ V∈Finset.univ\E,|f V|)+(∑ V∈E,|f V|)=∑ V,|f V| :=
    Finset.sum_sdiff (Finset.subset_univ E)
  have ha : |∑ V∈E,f V|≤ε := by linarith
  rw [abs_le] at ha
  unfold f at ha
  rw [Finset.sum_sub_distrib] at ha
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

private theorem row_bound (K : U→U→ℝ) (hK : garbling K) (V : U) (E : Finset U) :
    ∑ W∈E,K V W≤1 := by
  calc
    _≤∑ W,K V W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun W _ _=>hK.1 V W)
    _=1 := hK.2 V

private theorem joint_split_lower (K : U→U→ℝ) (hK : garbling K)
    (ε : ℝ) (H : budgetApprox true false K ε) : 6/23≤ε := by
  have h0 := (event_bounds true false K hK H S0 {u0}).1
  have h1 := (event_bounds true false K hK H S1 {u1}).1
  have h2 := (event_bounds true false K hK H S2 {u2}).1
  have h01 := (event_bounds true false K hK H S01 {u01}).1
  have h02 := (event_bounds true false K hK H S02 {u02}).1
  have h12 := (event_bounds true false K hK H S12 {u12}).1
  have r0 := row_bound K hK u0 {u0,u01,u02}
  have r1 := row_bound K hK u1 {u1,u01,u12}
  have r2 := row_bound K hK u2 {u2,u02,u12}
  have r01 := row_bound K hK u01 {u01}
  have r02 := row_bound K hK u02 {u02}
  have r12 := row_bound K hK u12 {u12}
  simp (disch := decide) only [univ_subsets,Finset.sum_insert,Finset.sum_singleton] at h0 h1 h2 h01 h02 h12
  norm_num [budgetKernel,S0,S1,S2,S01,S02,S12,
    u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Fin.forall_fin_succ] at h0 h1 h2 h01 h02 h12
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at r0 r1 r2 r01 r02 r12
  norm_num [u0,u1,u2,u01,u02,u12] at r0 r1 r2 r01 r02 r12
  linarith only [h0,h1,h2,h01,h02,h12,r0,r1,r2,r01,r02,r12]

private theorem split_joint_lower (K : U→U→ℝ) (hK : garbling K)
    (ε : ℝ) (H : budgetApprox false true K ε) : 1/42≤ε := by
  have h01 := (event_bounds false true K hK H S01 {u0,u1}).1
  have h02 := (event_bounds false true K hK H S02 {u0,u2}).1
  have h12 := (event_bounds false true K hK H S12 {u1,u2}).1
  have hf := (event_bounds false true K hK H S012 {u01,u02,u12}).1
  have a01 := row_bound K hK u0 {u0,u1,u01,u02,u12}
  have a10 := row_bound K hK u1 {u0,u1,u01,u02,u12}
  have a02 := row_bound K hK u0 {u0,u2,u01,u02,u12}
  have a20 := row_bound K hK u2 {u0,u2,u01,u02,u12}
  have a12 := row_bound K hK u1 {u1,u2,u01,u02,u12}
  have a21 := row_bound K hK u2 {u1,u2,u01,u02,u12}
  have b01 := row_bound K hK u01 {u0,u1,u01,u02,u12}
  have b02 := row_bound K hK u02 {u0,u2,u01,u02,u12}
  have b12 := row_bound K hK u12 {u1,u2,u01,u02,u12}
  simp (disch := decide) only [univ_subsets,Finset.sum_insert,Finset.sum_singleton] at h01 h02 h12 hf
  norm_num [budgetKernel,S01,S02,S12,S012,
    u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Fin.forall_fin_succ] at h01 h02 h12 hf
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at a01 a10 a02 a20 a12 a21 b01 b02 b12
  norm_num [u0,u1,u2,u01,u02,u12] at a01 a10 a02 a20 a12 a21 b01 b02 b12
  have hx := add_nonneg (add_nonneg (add_nonneg (hK.1 u0 u01) (hK.1 u0 u02)) (hK.1 u0 u12))
    (add_nonneg (add_nonneg (add_nonneg (hK.1 u1 u01) (hK.1 u1 u02)) (hK.1 u1 u12))
      (add_nonneg (add_nonneg (hK.1 u2 u01) (hK.1 u2 u02)) (hK.1 u2 u12)))
  dsimp [u0,u1,u2,u01,u02,u12] at hx
  linarith only [h01,h02,h12,hf,a01,a10,a02,a20,a12,a21,b01,b02,b12,hx]

def jointSplitRoute (A B : U) : ℝ :=
  if A.card=1 then
    if A=B then 17/23 else if B.card=2 ∧ A⊆B then 3/23 else 0
  else if A=B then 1 else 0

def splitJointRoute (A B : U) : ℝ :=
  if A.card=2 then
    if A=B then 25/84 else if B.card=1 ∧ B⊆A then 59/168 else 0
  else if A=B then 1 else 0

private theorem js_garbles : garbling jointSplitRoute := by
  constructor
  · intro A B
    unfold jointSplitRoute
    split_ifs <;> norm_num
  · intro A
    rcases subset_cases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [univ_subsets,Finset.sum_insert,Finset.sum_singleton]
      <;> norm_num [jointSplitRoute,u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Finset.ext_iff,Fin.forall_fin_succ]

private theorem sj_garbles : garbling splitJointRoute := by
  constructor
  · intro A B
    unfold splitJointRoute
    split_ifs <;> norm_num
  · intro A
    rcases subset_cases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [univ_subsets,Finset.sum_insert,Finset.sum_singleton]
      <;> norm_num [splitJointRoute,u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Finset.ext_iff,Fin.forall_fin_succ]

private theorem js_approx : budgetApprox true false jointSplitRoute (6/23) := by
  intro S
  rcases latent_cases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [budgetTV,univ_subsets,Finset.sum_insert,Finset.sum_singleton]
    <;> norm_num [budgetKernel,jointSplitRoute,
      S0,S1,S2,S01,S02,S12,S012,u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Finset.ext_iff,Fin.forall_fin_succ]

private theorem sj_approx : budgetApprox false true splitJointRoute (1/42) := by
  intro S
  rcases latent_cases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [budgetTV,univ_subsets,Finset.sum_insert,Finset.sum_singleton]
    <;> norm_num [budgetKernel,splitJointRoute,
      S0,S1,S2,S01,S02,S12,S012,u0,u1,u2,u01,u02,u12,u012,Finset.subset_iff,Finset.ext_iff,Fin.forall_fin_succ]

/-- Exact worst-case total variation deficiencies of the protected actual
three-site budget experiments over the entire output alphabet. -/
theorem actual_three_site_budget_deficiencies :
    garbling jointSplitRoute ∧ budgetApprox true false jointSplitRoute (6/23) ∧
    (∀ K : U→U→ℝ,garbling K→∀ ε : ℝ,budgetApprox true false K ε→6/23≤ε) ∧
    garbling splitJointRoute ∧ budgetApprox false true splitJointRoute (1/42) ∧
    (∀ K : U→U→ℝ,garbling K→∀ ε : ℝ,budgetApprox false true K ε→1/42≤ε) :=
  ⟨js_garbles,js_approx,joint_split_lower,sj_garbles,sj_approx,split_joint_lower⟩

#print axioms actual_three_site_budget_deficiencies
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.ApproximateBudgetDeficiency
