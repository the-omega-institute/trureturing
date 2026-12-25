/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank
   mirror-E: none(waiver:literal-fixed-excess-mark-rank)
   anchors: []
   utility: none
   digest: Exact row rank, nullity, and irreversible loss for actual fixed-excess mark-support observations. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationCoefficient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
open scoped BigOperators Matrix
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open Polynomial ActualDiamondDecoder DiamondExterior DiamondDirectedJoin DiamondLiteralPartition
open DiamondCapOwnedMarkGluing.CyclicFlags UniformFibreDecoder
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationCoefficient
noncomputable section

def positiveCoeff (j δ : ℕ) : ℕ := (positivePoly^j).coeff δ
def totalCoeff (d δ : ℕ) : ℕ := ((noncapPoly false)^d).coeff δ

/-- Actual feasible positional supports and true through sets in the
free positions of the original pinned word sampler. -/
abbrev Rows {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :=
  {B : Finset (Fin (n+2)) // Disjoint R B ∧ 0<positiveCoeff B.card δ}
abbrev Cols {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :=
  {S : Finset (Fin (n+2)) // Disjoint R S ∧ 0<totalCoeff S.card δ}

private theorem positive_le_total (d δ : ℕ) : positiveCoeff d δ≤totalCoeff d δ := by
  unfold positiveCoeff totalCoeff
  rw [show noncapPoly false=positivePoly+14 by simp [noncapPoly,positivePoly] <;> ring,
    add_pow,finsetSum_coeff]
  have h := Finset.single_le_sum (f := fun j : ℕ =>
      (positivePoly^j*(14:ℕ[X])^(d-j)*(d.choose j:ℕ[X])).coeff δ)
    (fun j _ => Nat.zero_le _) (show d∈Finset.range (d+1) by simp)
  simpa using h

private def rowColumn {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) (B : Rows R δ) : Cols R δ :=
  ⟨B.val,B.property.1,B.property.2.trans_le (positive_le_total _ _)⟩

/-- The observation matrix is defined by the actual number of literal
raw words satisfying the cap mask and the observed positive mark
support, divided by their actual fixed-excess mask-fibre cardinality. -/
def actualMatrix {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :
    Matrix (Rows R δ) (Cols R δ) ℚ :=
  fun B S => observationLikelihood R (Finset.univ \ S.val) B.val δ

private theorem free_cap_complement {n : ℕ} (R S : Finset (Fin (n+2))) (h : Disjoint R S) :
    R⊆Finset.univ \ S := by
  intro i hi
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  exact fun hj=>Finset.disjoint_left.mp h hi hj

/-- The literal likelihood is positive row/column scaling of subset
incidence. The row support is exactly the subset test. -/
theorem actual_matrix_coefficient {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (B : Rows R δ) (S : Cols R δ) :
    actualMatrix R δ B S =
      if B.val⊆S.val then
        (14:ℚ)^(S.val.card-B.val.card)*(positiveCoeff B.val.card δ:ℚ) /
          (totalCoeff S.val.card δ:ℚ)
      else 0 := by
  classical
  have hd : n+2-(Finset.univ \ S.val).card=S.val.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have hh := Finset.card_le_univ S.val
    simp only [Fintype.card_fin] at hh
    omega
  have hZ : 0<((noncapPoly false)^(n+2-(Finset.univ \ S.val).card)).coeff δ := by
    rw [hd]
    exact S.property.2
  have hsub : Disjoint (Finset.univ \ S.val) B.val ↔ B.val⊆S.val := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · intro h i hi
      by_contra hn
      exact h hn hi
    · intro h i hi hj
      exact hi (h hj)
  unfold actualMatrix
  rw [actual_observation_likelihood R _ B.val δ hR (free_cap_complement R S.val S.property.1) hZ]
  simp only [hsub,hd]
  rfl

/-- Every literal observation row has its own feasible true-through
column and a strictly positive diagonal entry. -/
private theorem actual_diagonal_pos {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (B : Rows R δ) :
    0<actualMatrix R δ B (rowColumn R δ B) := by
  rw [actual_matrix_coefficient R δ hR]
  change 0 < (if B.val⊆B.val then (14:ℚ)^(B.val.card-B.val.card)*
    (positiveCoeff B.val.card δ:ℚ)/(totalCoeff B.val.card δ:ℚ) else 0)
  rw [if_pos (Finset.Subset.rfl),Nat.sub_self,pow_zero,one_mul]
  exact div_pos (by exact_mod_cast B.property.2)
    (by exact_mod_cast (rowColumn R δ B).property.2)

/-- Linear row independence by actual triangular subset incidence:
evaluating at the through mask equal to the observation eliminates all
strictly smaller observations and all incomparable supports. -/
theorem actual_rows_independent {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) : LinearIndependent ℚ (actualMatrix R δ).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have aux : ∀ d : ℕ, ∀ B : Rows R δ, B.val.card=d → f B=0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro B hd
      let S := rowColumn R δ B
      have hsum : (∑ C : Rows R δ,f C*actualMatrix R δ C S)=0 := by
        have h := congrFun hf S
        simpa [Matrix.row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
      have hrest : (∑ C ∈ (Finset.univ.erase B),f C*actualMatrix R δ C S)=0 := by
        apply Finset.sum_eq_zero
        intro C hC
        by_cases hsub : C.val⊆B.val
        · have hne : C.val≠B.val := fun h => (Finset.ne_of_mem_erase hC) (Subtype.ext h)
          have hlt : C.val.card<d := by
            rw [←hd]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
          rw [ih C.val.card hlt C rfl,zero_mul]
        · rw [actual_matrix_coefficient R δ hR]
          simpa [S,rowColumn,hsub]
      rw [←Finset.add_sum_erase (s:=Finset.univ) _ (Finset.mem_univ B),hrest,add_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (actual_diagonal_pos R δ hR B).ne'
  intro B
  exact aux B.val.card B rfl

/-- Exact rank and nullity of the actual fixed-excess observation
matrix. Feasible input and observation cardinalities are determined by
positive coefficients of their literal polynomials. -/
theorem actual_rank_nullity {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) :
    (actualMatrix R δ).rank=Fintype.card (Rows R δ) ∧
    Module.finrank ℚ (actualMatrix R δ).mulVecLin.ker =
      Fintype.card (Cols R δ)-Fintype.card (Rows R δ) := by
  have hr := (actual_rows_independent R δ hR).rank_matrix
  have hd := (actualMatrix R δ).mulVecLin.finrank_range_add_finrank_ker
  change (actualMatrix R δ).rank+Module.finrank ℚ (actualMatrix R δ).mulVecLin.ker=
    Module.finrank ℚ (Cols R δ→ℚ) at hd
  rw [hr,Module.finrank_fintype_fun_eq_card] at hd
  exact ⟨hr,by omega⟩

/-- A feasible through set absent from the observation support gives
strictly positive kernel dimension for the actual physical matrix. -/
theorem actual_missing_support_rank_loss {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (S : Cols R δ) (hS : positiveCoeff S.val.card δ=0) :
    0<Module.finrank ℚ (actualMatrix R δ).mulVecLin.ker := by
  have hinj : Function.Injective (rowColumn R δ) := fun B C h =>
    Subtype.ext (congrArg (fun X : Cols R δ=>X.val) h)
  have hns : ¬Function.Surjective (rowColumn R δ) := by
    intro h
    obtain ⟨B,hB⟩ := h S
    have hv : B.val=S.val := congrArg Subtype.val hB
    have hp := B.property.2
    rw [hv,hS] at hp
    exact (lt_irrefl _ hp)
  have hc := Fintype.card_lt_of_injective_not_surjective (rowColumn R δ) hinj hns
  rw [(actual_rank_nullity R δ hR).2]
  omega

/-- Every actual observation column is a normalized conditional
distribution on feasible observation supports. -/
theorem actual_matrix_column_sum {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (S : Cols R δ) :
    (∑ B : Rows R δ,actualMatrix R δ B S)=1 := by
  classical
  let A := Finset.univ \ S.val
  let F := fibre (physical R δ) (fun w=>typePositions w 2) A
  have hRA : R⊆A := free_cap_complement R S.val S.property.1
  have hd : n+2-A.card=S.val.card := by
    dsimp [A]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have hh := Finset.card_le_univ S.val
    simp only [Fintype.card_fin] at hh
    omega
  have hden := exact_mask_coeff R A δ false hR hRA
  change F.card=18^A.card*((noncapPoly false)^(n+2-A.card)).coeff δ at hden
  rw [hd] at hden
  have hF : 0<F.card := by rw [hden]; exact Nat.mul_pos (by positivity) S.property.2
  let U := Finset.univ.filter (fun B : Finset (Fin (n+2)) => Disjoint R B ∧ 0<positiveCoeff B.card δ)
  have hU (w : Fin (n+2)→Fin 64) (hw : w∈F) : positiveSupport w∈U := by
    let B := positiveSupport w
    have hobs : w∈observedPhysical R A B δ := Finset.mem_filter.mpr ⟨hw,rfl⟩
    have hAB : Disjoint A B := by
      by_contra hn
      have he := actual_incompatible_observation_empty R A B δ hR hRA hn
      rw [he] at hobs
      exact Finset.notMem_empty _ hobs
    have hRdis : Disjoint R B := Finset.disjoint_of_subset_left hRA hAB
    have hcount : 0<(observedPhysical R A B δ).card := Finset.card_pos.mpr ⟨w,hobs⟩
    rw [actual_observation_count R A B δ hR hRA hAB] at hcount
    have hp : 0<positiveCoeff B.card δ := by
      by_contra! hn
      have hz : positiveCoeff B.card δ=0 := Nat.eq_zero_of_le_zero hn
      simp [positiveCoeff] at hz
      rw [hz,mul_zero] at hcount
      exact (lt_irrefl _ hcount)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRdis,hp⟩
  have hsum : (∑ B∈U,(observedPhysical R A B δ).card)=F.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter F U (fun w=>positiveSupport w)
    change (∑ B∈U,(observedPhysical R A B δ).card)=(F.filter fun w=>positiveSupport w∈U).card at h
    have hf : (F.filter fun w=>positiveSupport w∈U)=F := Finset.filter_true_of_mem hU
    rw [hf] at h
    exact h
  have hsum' : (∑ B : Rows R δ,(observedPhysical R A B.val δ).card)=F.card := by
    exact (Finset.sum_subtype U (fun B => by simp [U])
      (fun B => (observedPhysical R A B δ).card)).symm.trans hsum
  change (∑ B : Rows R δ, ((observedPhysical R A B.val δ).card:ℚ)/(F.card:ℚ))=1
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  have hh : (∑ B : Rows R δ,((observedPhysical R A B.val δ).card:ℚ))=F.card := by exact_mod_cast hsum'
  rw [hh]
  exact mul_inv_cancel₀ (by exact_mod_cast hF.ne')

/-- Positive nullity furnishes a nonzero zero-total signed mask law
with exactly vanishing actual mark-support readout. This is
irreversible loss, not numerical ill-conditioning. -/
theorem actual_indistinguishable_signed_law {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (S : Cols R δ) (hS : positiveCoeff S.val.card δ=0) :
    ∃ f : Cols R δ→ℚ, f≠0 ∧ (∑ T,f T)=0 ∧ (actualMatrix R δ).mulVec f=0 := by
  classical
  have hp := actual_missing_support_rank_loss R δ hR S hS
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hn : (f.val : Cols R δ→ℚ)≠0 := fun h => hf (Subtype.ext h)
  have hz : (actualMatrix R δ).mulVec f.val=0 := f.property
  refine ⟨f.val,hn,?_,hz⟩
  calc
    (∑ T,f.val T) = ∑ T,∑ B : Rows R δ,actualMatrix R δ B T*f.val T := by
      apply Finset.sum_congr rfl
      intro T _
      rw [←Finset.sum_mul,actual_matrix_column_sum R δ hR T,one_mul]
    _ = ∑ B : Rows R δ,∑ T,actualMatrix R δ B T*f.val T := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro B _
      exact congrFun hz B

/-- Exact injectivity criterion expressed by actual feasible
through sets: every such set must itself occur as a positive support. -/
theorem actual_matrix_injective_iff {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) :
    Function.Injective (actualMatrix R δ).mulVec ↔
      ∀ S : Cols R δ,0<positiveCoeff S.val.card δ := by
  constructor
  · intro h S
    by_contra! hn
    have hz : positiveCoeff S.val.card δ=0 := Nat.eq_zero_of_le_zero hn
    obtain ⟨f,hf,_,hfz⟩ := actual_indistinguishable_signed_law R δ hR S hz
    have hzero : (actualMatrix R δ).mulVec f=(actualMatrix R δ).mulVec 0 := by simpa using hfz
    exact hf (h hzero)
  · intro h
    let e : Rows R δ ≃ Cols R δ :=
      { toFun := rowColumn R δ
        invFun := fun S : Cols R δ => ⟨S.val,S.property.1,h S⟩
        left_inv := fun B => Subtype.ext rfl
        right_inv := fun S => Subtype.ext rfl }
    have hc := Fintype.card_congr e
    have hk : Module.finrank ℚ (actualMatrix R δ).mulVecLin.ker=0 := by
      rw [(actual_rank_nullity R δ hR).2, hc,Nat.sub_self]
    have hinj : Function.Injective (actualMatrix R δ).mulVecLin :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
    exact hinj

/-- A missing support gives two disjoint probability laws on actual
through masks with exactly identical observed mark-support
distributions. The input total variation is one. -/
theorem actual_indistinguishable_probabilities {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (S : Cols R δ) (hS : positiveCoeff S.val.card δ=0) :
    ∃ μ ν : Cols R δ→ℚ,
      (∀ T,0≤μ T) ∧ (∀ T,0≤ν T) ∧ (∑ T,μ T)=1 ∧ (∑ T,ν T)=1 ∧
      (∀ T,μ T*ν T=0) ∧
      (∑ T,|μ T-ν T|)/2=1 ∧
      (actualMatrix R δ).mulVec μ=(actualMatrix R δ).mulVec ν := by
  classical
  obtain ⟨f,hf,hs,hz⟩ := actual_indistinguishable_signed_law R δ hR S hS
  let p (T : Cols R δ) : ℚ := max (f T) 0
  let q (T : Cols R δ) : ℚ := max (-f T) 0
  have hp (T : Cols R δ) : 0≤p T := le_max_right _ _
  have hq (T : Cols R δ) : 0≤q T := le_max_right _ _
  have hsplit (T : Cols R δ) : p T-q T=f T := by
    rcases le_total 0 (f T) with h|h
    · simp [p,q,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [p,q,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have heq : (∑ T,p T)=(∑ T,q T) := by
    have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun T _=>hsplit T)
    rw [Finset.sum_sub_distrib,hs] at h
    exact sub_eq_zero.mp h
  let C : ℚ := ∑ T,p T
  have hC : 0<C := by
    by_contra! hn
    have hp0 : (∑ T,p T)=0 := le_antisymm hn (Finset.sum_nonneg fun T _=>hp T)
    have hq0 : (∑ T,q T)=0 := heq.symm.trans hp0
    apply hf
    funext T
    have hpT := (Finset.sum_eq_zero_iff_of_nonneg (fun T _=>hp T)).mp hp0 T (Finset.mem_univ T)
    have hqT := (Finset.sum_eq_zero_iff_of_nonneg (fun T _=>hq T)).mp hq0 T (Finset.mem_univ T)
    rw [←hsplit T,hpT,hqT,sub_self]
    rfl
  let μ (T : Cols R δ) := p T/C
  let ν (T : Cols R δ) := q T/C
  have hnμ (T : Cols R δ) : 0≤μ T := div_nonneg (hp T) hC.le
  have hnν (T : Cols R δ) : 0≤ν T := div_nonneg (hq T) hC.le
  have hmμ : (∑ T,μ T)=1 := by
    dsimp [μ]
    rw [←Finset.sum_div]
    exact div_self hC.ne'
  have hmν : (∑ T,ν T)=1 := by
    dsimp [ν]
    rw [←Finset.sum_div,←heq]
    exact div_self hC.ne'
  have hdis (T : Cols R δ) : μ T*ν T=0 := by
    rcases le_total 0 (f T) with h|h
    · simp [μ,ν,p,q,max_eq_right (neg_nonpos.mpr h)]
    · simp [μ,ν,p,q,max_eq_right h]
  have htv (T : Cols R δ) : |μ T-ν T|=μ T+ν T := by
    rcases mul_eq_zero.mp (hdis T) with h|h
    · rw [h,zero_sub,abs_neg,abs_of_nonneg (hnν T),zero_add]
    · rw [h,sub_zero,abs_of_nonneg (hnμ T),add_zero]
  have hd : μ-ν=C⁻¹ • f := by
    funext T
    change p T/C-q T/C=C⁻¹*f T
    rw [←sub_div,hsplit,div_eq_mul_inv,mul_comm]
  have he : (actualMatrix R δ).mulVecLin (μ-ν)=0 := by
    rw [hd,map_smul]
    change C⁻¹ • (actualMatrix R δ).mulVec f=0
    rw [hz,smul_zero]
  rw [map_sub] at he
  refine ⟨μ,ν,hnμ,hnν,hmμ,hmν,hdis,?_,sub_eq_zero.mp he⟩
  simp_rw [htv,Finset.sum_add_distrib,hmμ,hmν] <;> norm_num

#print axioms actual_matrix_injective_iff
#print axioms actual_indistinguishable_probabilities
#print axioms actual_matrix_coefficient
#print axioms actual_rows_independent
#print axioms actual_rank_nullity
#print axioms actual_missing_support_rank_loss
#print axioms actual_matrix_column_sum
#print axioms actual_indistinguishable_signed_law
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
