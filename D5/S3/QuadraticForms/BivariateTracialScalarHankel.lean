/- GID: D5/S3/QuadraticForms/BivariateTracialScalarHankel
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/BivariateTracialScalarHankel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual finite three-point scalar Hankel spectral representation with a positive definite leading block. -/
import Mathlib.Analysis.Matrix.Order
open Matrix
open scoped MatrixOrder
set_option autoImplicit false
namespace D5.S3.QuadraticForms.BivariateTracialScalarHankel
theorem selfAdjoint_extension {n k : Type} [Fintype n] [Fintype k] [DecidableEq k]
    (V W : Matrix n k ℝ) (hA : (Vᵀ * V).PosDef)
    (hK : (Vᵀ * W)ᵀ = Vᵀ * W) :
    ∃ T : Matrix n n ℝ, Tᵀ = T ∧ T * V = W := by
  let A := Vᵀ * V
  let C := A⁻¹
  have hAs : Aᵀ = A := by simp [A, transpose_mul]
  have hCs : Cᵀ = C := by simp [C, transpose_nonsing_inv, hAs]
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hCA : C * A = 1 := nonsing_inv_mul A hdet
  have hAC : A * C = 1 := mul_nonsing_inv A hdet
  let T := W * C * Vᵀ + V * C * Wᵀ - V * C * (Vᵀ * W) * C * Vᵀ
  refine ⟨T, ?_, ?_⟩
  · simp only [T, transpose_sub, transpose_add, transpose_mul, transpose_transpose, hCs, hK]
    rw [add_comm]
    simp only [Matrix.mul_assoc]
  · have hKt : Wᵀ * V = Vᵀ * W := by simpa [transpose_mul] using hK
    simp only [T, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    change W * (C * A) + V * (C * (Wᵀ * V)) -
      V * (C * (Vᵀ * (W * (C * A)))) = W
    rw [hCA, Matrix.mul_one, hKt, add_sub_cancel_right]
theorem spectral_moments {n : Type} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) (hT : T.IsHermitian) (x : n → ℝ) :
    ∃ w t : n → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k : ℕ,
      (∑ i, w i * t i ^ k) = x ⬝ᵥ (T ^ k *ᵥ x) := by
  let U := hT.eigenvectorUnitary
  let V : Matrix n n ℝ := U
  let t := hT.eigenvalues
  let y := Vᵀ *ᵥ x
  refine ⟨fun i => y i ^ 2, t, fun i => sq_nonneg _, ?_⟩
  intro k
  have hspec : T = (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U) (diagonal t) := by
    simpa [U, t] using hT.spectral_theorem
  have hpow : T ^ k = V * diagonal (fun i => t i ^ k) * Vᵀ := by
    rw [hspec, ← map_pow, diagonal_pow]
    simp only [Unitary.conjStarAlgAut_apply, V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp [y, dotProduct, mulVec, diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem scalar_hankel_measure (h : ℕ → ℝ)
    (hPSD : (of (fun i j : Fin 3 => h (i.val+j.val)) : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (hPD : (of (fun i j : Fin 2 => h (i.val+j.val)) : Matrix (Fin 2) (Fin 2) ℝ).PosDef) :
    ∃ w t : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k ≤ 4, ∑ i, w i * t i ^ k = h k := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := of (fun i j => h (i.val+j.val))
  let R := CFC.sqrt H
  have hR : Rᵀ = R := by
    have hs := (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq
    simpa only [conjTranspose_eq_transpose_of_trivial] using hs
  have hGram : Rᵀ * R = H := by
    rw [hR, ← pow_two]
    exact CFC.sq_sqrt H hPSD.nonneg
  let V : Matrix (Fin 3) (Fin 2) ℝ := of (fun i j => R i j.castSucc)
  let W : Matrix (Fin 3) (Fin 2) ℝ := of (fun i j => R i j.succ)
  have hA : Vᵀ * V = of (fun i j : Fin 2 => h (i.val+j.val)) := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i.castSucc j.castSucc) hGram
    simpa only [H, V, mul_apply, transpose_apply, of_apply, Fin.val_castSucc] using hh
  have hK : (Vᵀ * W)ᵀ = Vᵀ * W := by
    ext i j
    have he (a b : Fin 2) : (Vᵀ * W) a b = h (a.val + (b.val+1)) := by
      have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a.castSucc b.succ) hGram
      simpa only [H, V, W, mul_apply, transpose_apply, of_apply, Fin.val_castSucc, Fin.val_succ] using hh
    rw [transpose_apply, he, he]
    congr 1; omega
  obtain ⟨T,hT,hTV⟩ := selfAdjoint_extension V W (hA ▸ hPD) hK
  let v : Fin 3 → Fin 3 → ℝ := fun j i => R i j
  have hTv (j : Fin 2) : T *ᵥ v j.castSucc = v j.succ := by
    funext i
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ => M i j) hTV
    simpa only [V, W, v, mul_apply, mulVec, dotProduct, of_apply] using hh
  have hm (i j : Fin 3) : v i ⬝ᵥ v j = h (i.val+j.val) := by
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hGram
    simpa only [H, v, mul_apply, transpose_apply, of_apply, dotProduct] using hh
  have ht0 : T *ᵥ v 0 = v 1 := hTv 0
  have ht1 : T *ᵥ v 1 = v 2 := hTv 1
  have hs : T.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hT
  obtain ⟨w,t,hw,ht⟩ := spectral_moments T hs (v 0)
  refine ⟨w,t,hw,?_⟩
  intro k hk
  rw [ht]
  have hsym (a b : Fin 3 → ℝ) : a ⬝ᵥ T *ᵥ b = (T *ᵥ a) ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  interval_cases k
  · simpa using hm 0 0
  · simpa [ht0] using hm 0 1
  · rw [pow_succ, pow_one, ← mulVec_mulVec, ht0, ht1]
    exact hm 0 2
  · rw [pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ht0, ← mulVec_mulVec, ht1, hsym, ht0]
    exact hm 1 2
  · rw [pow_succ, pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ht0, ← mulVec_mulVec, ht1,
      ← mulVec_mulVec, hsym, ht0, hsym, ht1]
    exact hm 2 2
/-- A degenerate one-point residual is also represented with three slots (two zero weights). -/
theorem scalar_point_measure (m a : ℝ) (hm : 0 ≤ m) :
    ∃ w t : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k : ℕ,
      ∑ i, w i * t i ^ k = m * a ^ k := by
  refine ⟨fun i => if i = 0 then m else 0, fun _ => a, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [hi, hm]
  · intro k
    simp
end D5.S3.QuadraticForms.BivariateTracialScalarHankel
