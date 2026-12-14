/- GID: D5/S3/Analytic/Andreief
   generality: G
   mirror-B: D5/B/S3/Analytic/Andreief
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.Pi]
   utility: none
   digest: Integrating two evaluation determinants contracts them to a determinant of integrals. -/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Andréief's identity for a finite product measure -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Andreief

open MeasureTheory Matrix Equiv Finset
open scoped BigOperators

/-- The integral of two determinants of evaluations against the same product measure
is the determinant of the mixed pairings multiplied by the number of permutations.
Only the mixed products of individual functions need be integrable. -/
theorem integral_det_mul_det {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (f g : ι → α → ℝ)
    (h : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    (∫ x : ι → α, (of (fun i j => f i (x j))).det * (of (fun i j => g i (x j))).det
      ∂(Measure.pi fun _ => μ)) =
      (Fintype.card ι).factorial * (of (fun i j => ∫ t, f i t * g j t ∂μ)).det := by
  classical
  let ε (σ : Perm ι) : ℝ := ((Perm.sign σ : ℤ) : ℝ)
  let μpi := Measure.pi (fun _ : ι => μ)
  let term (σ τ : Perm ι) (x : ι → α) : ℝ :=
    (ε σ * ε τ) * ∏ j, (f (σ j) (x j) * g (τ j) (x j))
  have ht (σ τ : Perm ι) : Integrable (term σ τ) μpi :=
    (Integrable.fintype_prod (μ := fun _ : ι => μ) (fun j => h (σ j) (τ j))).const_mul _
  let M : Matrix ι ι ℝ := of (fun i j => ∫ t, f i t * g j t ∂μ)
  have hexpand (x : ι → α) :
      (of (fun i j => f i (x j))).det * (of (fun i j => g i (x j))).det =
        ∑ σ : Perm ι, ∑ τ : Perm ι, term σ τ x := by
    rw [det_apply', det_apply', Finset.sum_mul]
    simp_rw [Finset.mul_sum, of_apply]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    unfold term ε
    rw [Finset.prod_mul_distrib]
    ac_rfl
  change (∫ x, _ ∂μpi) = (Fintype.card ι).factorial * M.det
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => ht σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ => ht _ τ)]
  have hterm (σ τ : Perm ι) :
      (∫ x, term σ τ x ∂μpi) = ε σ * (ε τ * ∏ j, M (σ j) (τ j)) := by
    unfold term μpi
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j a => f (σ j) a * g (τ j) a)]
    exact mul_assoc _ _ _
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner (σ : Perm ι) :
      (∑ τ : Perm ι, ε τ * ∏ j, M (σ j) (τ j)) = ε σ * M.det := by
    have heq : (∑ τ : Perm ι, ε τ * ∏ j, M (σ j) (τ j)) =
        (M.transpose.submatrix id σ).det := by
      simp only [det_apply', ε, transpose_apply, submatrix_apply, id_eq]
    rw [heq, det_permute', det_transpose]
  have hsign (σ : Perm ι) : ε σ * ε σ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [ε, hσ]
  simp_rw [hinner, ← mul_assoc, hsign, one_mul]
  simp [Fintype.card_perm]

end D5.S3.Analytic.Andreief
