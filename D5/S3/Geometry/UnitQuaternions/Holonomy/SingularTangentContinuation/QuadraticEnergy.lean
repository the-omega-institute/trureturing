/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/QuadraticEnergy
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/QuadraticEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Spectrum]
   utility: none
   digest: The extrema of real symmetric matrix energy on the Euclidean unit sphere are its extremal eigenvalues. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

open Matrix Unitary Polynomial
open scoped Matrix

set_option autoImplicit false

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.QuadraticEnergy

def unitEnergies (A : Matrix (Fin 9) (Fin 9) ℝ) : Set ℝ :=
  {x | ∃ v : Fin 9 → ℝ, v ⬝ᵥ v = 1 ∧ x = v ⬝ᵥ (A *ᵥ v)}

private theorem orthogonal_vector_energy (U : Matrix (Fin 9) (Fin 9) ℝ)
    (h : U * Uᵀ = 1) (v : Fin 9 → ℝ) :
    (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private theorem spectral_coordinates {A : Matrix (Fin 9) (Fin 9) ℝ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin 9) (Fin 9) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      ∀ v : Fin 9 → ℝ, v ⬝ᵥ (A *ᵥ v) =
        ∑ i, hA.eigenvalues i * (Uᵀ *ᵥ v) i ^ 2 := by
  let U := hA.eigenvectorUnitary
  let B : Matrix (Fin 9) (Fin 9) ℝ := U
  have es : star B = Bᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hl : B * U.1ᵀ = 1 := by
    change B * Bᵀ = 1
    rw [← es]
    exact Unitary.coe_mul_star_self U
  have hr : Bᵀ * B = 1 := mul_eq_one_comm.mp hl
  refine ⟨B, hl, hr, fun v => ?_⟩
  have e : A = B * diagonal hA.eigenvalues * Bᵀ := by
    conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply]
    change B * diagonal hA.eigenvalues * star B = _
    rw [es]
  conv_lhs => rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let w := Bᵀ *ᵥ v
  change v ⬝ᵥ (B *ᵥ (diagonal hA.eigenvalues *ᵥ w)) =
    ∑ i, hA.eigenvalues i * (w i) ^ 2
  rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem gram_energy_extrema {A : Matrix (Fin 9) (Fin 9) ℝ}
    (hA : A.IsHermitian) {low high : ℝ} (hlow : IsLeast (spectrum ℝ A) low)
    (hhigh : IsGreatest (spectrum ℝ A) high) :
    IsLeast (unitEnergies A) low ∧ IsGreatest (unitEnergies A) high := by
  obtain ⟨U, hl, hr, forms⟩ := spectral_coordinates hA
  have energy (w : Fin 9 → ℝ) : w ⬝ᵥ w = ∑ i, w i ^ 2 := by simp [dotProduct, sq]
  have attains (x : ℝ) (hx : x ∈ spectrum ℝ A) : x ∈ unitEnergies A := by
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i,rfl⟩ := hx
    let w : Fin 9 → ℝ := Pi.single i 1
    let v : Fin 9 → ℝ := U *ᵥ w
    have tr : Uᵀ *ᵥ v = w := by
      change Uᵀ *ᵥ (U *ᵥ w) = _
      rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
    have wn : w ⬝ᵥ w = 1 := by
      rw [energy]
      simp [w, Pi.single_apply]
    refine ⟨v, ?_, ?_⟩
    · rw [← orthogonal_vector_energy U hl v, tr, wn]
    · rw [forms, tr]
      simp [w, Pi.single_apply, apply_ite]
  refine ⟨⟨attains _ hlow.1, ?_⟩, ⟨attains _ hhigh.1, ?_⟩⟩
  · rintro x ⟨v, hv, rfl⟩
    let w := Uᵀ *ᵥ v
    have normw : ∑ i, w i ^ 2 = 1 := by
      rw [← energy, orthogonal_vector_energy U hl v, hv]
    rw [forms]
    change low ≤ ∑ i, hA.eigenvalues i * w i ^ 2
    conv_lhs => rw [← mul_one low, ← normw, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hlow.2 (hA.eigenvalues_mem_spectrum_real i)) (sq_nonneg _))
  · rintro x ⟨v, hv, rfl⟩
    let w := Uᵀ *ᵥ v
    have normw : ∑ i, w i ^ 2 = 1 := by
      rw [← energy, orthogonal_vector_energy U hl v, hv]
    rw [forms]
    change ∑ i, hA.eigenvalues i * w i ^ 2 ≤ high
    conv_rhs => rw [← mul_one high, ← normw, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hhigh.2 (hA.eigenvalues_mem_spectrum_real i)) (sq_nonneg _))

end D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.QuadraticEnergy
