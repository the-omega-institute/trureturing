/- GID: D5/S3/Observer/Tomography/HermitianMedianPerturbation
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/HermitianMedianPerturbation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the Hermitian median when a scalar shift has small rank and off-diagonal noise is bounded. -/

import D5.S3.Weil.ZetaLinear.Weyl
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Order.Interval.Finset.Fin

/-!
# A median perturbation bound from rank and row sums
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix RHLinalg Unitary

namespace D5.S3.Observer.Tomography.HermitianMedianPerturbation

private theorem count_spectral_map {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (p : ℝ → Prop) [DecidablePred p] :
    #{i | p ((specMap_isHermitian hA f).eigenvalues i)} =
      #{i | p (f (hA.eigenvalues i))} := by
  let M := specMap hA f
  have hm : M.IsHermitian := specMap_isHermitian hA f
  have factors : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (↑(f (hA.eigenvalues i)) : ℂ)) := by
    unfold M specMap
    rw [conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc, coe_star_mul_self, one_mul]
    rw [charpoly_diagonal]
    apply Finset.prod_congr rfl
    intro i _
    rfl
  have roots : M.charpoly.roots = Multiset.map (fun i => (↑(f (hA.eigenvalues i)) : ℂ)) (univ : Finset n).val := by
    rw [factors, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have obs := congrArg (Multiset.countP (p ∘ Complex.re)) (hm.roots_charpoly_eq_eigenvalues.symm.trans roots)
  have hcoerce (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := Complex.ofReal_re x
  simp only [Multiset.countP_map, Function.comp_def, Complex.ofReal_re, hcoerce] at obs
  change (univ.filter fun i => p (hm.eigenvalues i)).card = _
  simpa only [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter] using obs

private theorem matrix_shift_eq_specMap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (level : ℝ) :
    A - algebraMap ℂ (Matrix n n ℂ) (level : ℂ) = specMap hA (fun x => x-level) := by
  let U := conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary
  change _ = U (diagonal fun i => (↑(hA.eigenvalues i-level) : ℂ))
  rw [show (diagonal fun i => (↑(hA.eigenvalues i-level) : ℂ)) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) - algebraMap ℂ (Matrix n n ℂ) (level : ℂ) by
        rw [algebraMap_eq_diagonal, diagonal_sub]
        congr 1
        funext i
        exact Complex.ofReal_sub _ _]
  rw [map_sub, show U (algebraMap ℂ (Matrix n n ℂ) (level : ℂ)) = _ from
    U.toAlgEquiv.commutes (level : ℂ)]
  rw [← hA.spectral_theorem]

private theorem negative_shift_eq_specMap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (level : ℝ) :
    -(A - algebraMap ℂ (Matrix n n ℂ) (level : ℂ)) = specMap hA (fun x => level-x) := by
  rw [matrix_shift_eq_specMap hA level]
  unfold specMap
  rw [← map_neg, diagonal_neg]
  congr 1
  apply congrArg diagonal
  funext i
  exact calc
    -(↑(hA.eigenvalues i-level) : ℂ) = ↑(-(hA.eigenvalues i-level)) := (Complex.ofReal_neg _).symm
    _ = _ := congrArg Complex.ofReal (neg_sub _ _)

private theorem posIndex_le_rank {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : posIndex hA ≤ A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype, posIndex]
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.ne'

private theorem sorted_median_mem {q : ℕ} {A : Matrix (Fin (2*q+1)) (Fin (2*q+1)) ℂ}
    (hA : A.IsHermitian) (lo hi : ℝ)
    (lowerCount : #{i | hA.eigenvalues i < lo} ≤ q)
    (upperCount : #{i | hi < hA.eigenvalues i} ≤ q) :
    hA.eigenvalues₀ ⟨q, by rw [Fintype.card_fin]; omega⟩ ∈ Set.Icc lo hi := by
  classical
  let r := Fin.castOrderIso (Fintype.card_fin (2*q+1))
  let sorted : Fin (2*q+1) → ℝ := fun j => hA.eigenvalues₀ (r.symm j)
  let mid : Fin (2*q+1) := ⟨q, by omega⟩
  have anti : Antitone sorted := fun _ _ h => hA.eigenvalues₀_antitone (r.symm.monotone h)
  have count (pred : ℝ → Prop) [DecidablePred pred] :
      #{i | pred (sorted i)} = #{i | pred (hA.eigenvalues i)} := by
    rw [card_eigenvalues_reindex hA pred]
    apply Finset.card_nbij' r.symm r
    · intro i hi
      simpa [sorted] using hi
    · intro i hi
      simpa [sorted] using hi
    · intro i _
      exact r.apply_symm_apply i
    · intro i _
      exact r.symm_apply_apply i
  change lo ≤ sorted mid ∧ sorted mid ≤ hi
  constructor
  · by_contra! below
    have sub : Ici mid ⊆ {i ∈ (univ : Finset (Fin (2*q+1))) | sorted i < lo} := by
      intro i h
      exact mem_filter.mpr ⟨mem_univ _, (anti (mem_Ici.mp h)).trans_lt below⟩
    have excess := (card_le_card sub).trans ((count (fun x => x < lo)).trans_le lowerCount)
    rw [Fin.card_Ici] at excess
    change 2*q+1-q ≤ q at excess
    omega
  · by_contra! above
    have sub : Iic mid ⊆ {i ∈ (univ : Finset (Fin (2*q+1))) | hi < sorted i} := by
      intro i h
      exact mem_filter.mpr ⟨mem_univ _, above.trans_le (anti (mem_Iic.mp h))⟩
    have excess := (card_le_card sub).trans ((count (fun x => hi < x)).trans_le upperCount)
    rw [Fin.card_Iic] at excess
    change q+1 ≤ q at excess
    omega

private theorem row_noise_eigenvalues {q : ℕ}
    {E : Matrix (Fin (2*q+1)) (Fin (2*q+1)) ℂ} (hE : E.IsHermitian) (ε : ℝ)
    (diag : ∀ i, E i i = 0) (bound : ∀ i j, i ≠ j → ‖E i j‖ ≤ ε) :
    ∀ k, |hE.eigenvalues k| ≤ (2*q : ℝ) * ε := by
  intro k
  have ev : Module.End.HasEigenvalue (Matrix.toLin' E) (↑(hE.eigenvalues k) : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    rw [Module.End.hasEigenvector_iff]
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      rw [Matrix.toLin'_apply']
      exact hE.mulVec_eigenvectorBasis k
    · intro hz
      have zero : hE.eigenvectorBasis k = 0 := by ext i; exact congrFun hz i
      exact (norm_ne_zero_iff.mp (by rw [hE.eigenvectorBasis.norm_eq_one]; norm_num)) zero
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball ev
  rw [mem_closedBall_iff_norm', diag, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hi
  refine hi.trans ?_
  calc
    _ ≤ ∑ j ∈ (univ : Finset (Fin (2*q+1))).erase i, ε :=
      sum_le_sum fun j hj => bound i j (Ne.symm (ne_of_mem_erase hj))
    _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul, Nat.cast_mul]

private theorem indexAbove_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (eq : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (δ : ℝ) : posIndexAbove hA δ = posIndexAbove hB δ := by
  subst B
  rfl

private theorem shift_posIndexAbove {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (level δ : ℝ)
    (hT : (A - algebraMap ℂ (Matrix n n ℂ) (level : ℂ)).IsHermitian) :
    posIndexAbove hT δ = #{i | level+δ < hA.eigenvalues i} := by
  rw [indexAbove_eq (matrix_shift_eq_specMap hA level) hT (specMap_isHermitian hA _) δ]
  unfold posIndexAbove
  rw [count_spectral_map hA (fun x => x-level) (fun x => δ < x)]
  congr 1
  ext i
  simp [lt_sub_iff_add_lt, add_comm]

private theorem neg_shift_posIndexAbove {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (level δ : ℝ)
    (hT : (-(A - algebraMap ℂ (Matrix n n ℂ) (level : ℂ))).IsHermitian) :
    posIndexAbove hT δ = #{i | hA.eigenvalues i < level-δ} := by
  rw [indexAbove_eq (negative_shift_eq_specMap hA level) hT (specMap_isHermitian hA _) δ]
  unfold posIndexAbove
  rw [count_spectral_map hA (fun x => level-x) (fun x => δ < x)]
  congr 1
  ext i
  simp [lt_sub_iff_add_lt, add_comm]

/-- With a low-rank shift, entrywise row noise confines the perturbed
middle eigenvalue to the interval around the unperturbed shift. -/
theorem median_noise_of_rank_shift {q : ℕ} {A E : Matrix (Fin (2*q+1)) (Fin (2*q+1)) ℂ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (level ε : ℝ)
    (rank : (A - algebraMap ℂ _ (level : ℂ)).rank ≤ q)
    (diag : ∀ i, E i i = 0) (bound : ∀ i j, i ≠ j → ‖E i j‖ ≤ ε) :
    (hA.add hE).eigenvalues₀ ⟨q, by rw [Fintype.card_fin]; omega⟩ ∈
      Set.Icc (level-(2*q : ℝ)*ε) (level+(2*q : ℝ)*ε) := by
  let C := algebraMap ℂ (Matrix (Fin (2*q+1)) (Fin (2*q+1)) ℂ) (level : ℂ)
  let S := A - C
  let T := (A+E) - C
  let δ : ℝ := (2*q : ℝ)*ε
  have hC : C.IsHermitian := by
    unfold C
    rw [algebraMap_eq_diagonal]
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal level)
  have hS : S.IsHermitian := hA.sub hC
  have hT : T.IsHermitian := (hA.add hE).sub hC
  have addEquality : S+E = T := by unfold S T; abel
  have above : posIndexAbove hT δ ≤ q := by
    rw [← indexAbove_eq addEquality (hS.add hE) hT δ]
    exact (weyl_posIndexAbove_le hS hE (row_noise_eigenvalues hE ε diag bound)).trans
      ((posIndex_le_rank hS).trans rank)
  have negativeAddEquality : -S + -E = -T := by rw [← neg_add, addEquality]
  have negRank : (-S).rank ≤ q := by
    have h := Matrix.rank_smul_of_mem_nonZeroDivisors S
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
    rw [neg_one_smul] at h
    exact h.trans_le rank
  have negativeDiag : ∀ i, (-E) i i = 0 := by simp [diag]
  have negativeBound : ∀ i j, i ≠ j → ‖(-E) i j‖ ≤ ε := by
    intro i j ne
    simpa using bound i j ne
  have below : posIndexAbove hT.neg δ ≤ q := by
    rw [← indexAbove_eq negativeAddEquality (hS.neg.add hE.neg) hT.neg δ]
    exact (weyl_posIndexAbove_le hS.neg hE.neg
      (row_noise_eigenvalues hE.neg ε negativeDiag negativeBound)).trans
      ((posIndex_le_rank hS.neg).trans negRank)
  rw [shift_posIndexAbove (hA.add hE) level δ hT] at above
  rw [neg_shift_posIndexAbove (hA.add hE) level δ hT.neg] at below
  exact sorted_median_mem (hA.add hE) _ _ below above

#print axioms median_noise_of_rank_shift

end D5.S3.Observer.Tomography.HermitianMedianPerturbation
