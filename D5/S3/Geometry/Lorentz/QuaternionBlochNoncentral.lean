/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochNoncentral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize an ordered quaternion filter at an arbitrary positive-trace Bloch input. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochCenter
import Batteries.Tactic.OpenPrivate

open scoped Matrix Quaternion InnerProductSpace ComplexOrder
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix blochMatrix_trace bloch_blochMatrix)

open private spin_factor scale_blochMatrix from D5.S3.Geometry.Lorentz.QuaternionBlochCenter

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

private def pureInput (x : BlochVec) : ℍ[ℝ] := ⟨0, x 0, x 1, x 2⟩

def rotate (c : ℍ[ℝ]) (x : BlochVec) : BlochVec :=
  xyz (c * pureInput x * c⁻¹)

private theorem xyz_smul (a : ℝ) (q : ℍ[ℝ]) : xyz (a • q) = a • xyz q := by
  ext j
  fin_cases j <;> simp [xyz]

private theorem raw_rotation_star (c : ℍ[ℝ]) (x : BlochVec) :
    spinQ c * blochMatrix 1 x * (spinQ c)ᴴ =
      blochMatrix (Quaternion.normSq c) (xyz (c * pureInput x * star c)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinQ, pureInput, blochMatrix, xyz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Quaternion.normSq_def', pow_two, Complex.div_re,
      Complex.div_im, Complex.normSq] <;> ring

private theorem raw_rotation (c : ℍ[ℝ]) (x : BlochVec) (hc : c ≠ 0) :
    spinQ c * blochMatrix 1 x * (spinQ c)ᴴ =
      ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix 1 (rotate c x) := by
  have hn := Quaternion.normSq_ne_zero.mpr hc
  rw [raw_rotation_star, scale_blochMatrix, mul_one, rotate, ← xyz_smul,
    Quaternion.inv_def, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hn, one_smul]

def denominator (w : ℍ[ℝ]) (x : BlochVec) : ℝ :=
  1 + ‖xyz w‖ ^ 2 + 2 * inner ℝ (xyz w) x

def numerator (w : ℍ[ℝ]) (x : BlochVec) : BlochVec :=
  (1 - ‖xyz w‖ ^ 2) • x + (2 * (1 + inner ℝ (xyz w) x)) • xyz w

private theorem raw_filter (w : ℍ[ℝ]) (x : BlochVec) :
    spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ =
      blochMatrix (denominator w x) (numerator w x) := by
  unfold denominator numerator
  rw [EuclideanSpace.real_norm_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinFilter, blochMatrix, xyz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, pow_two, Complex.div_re, Complex.div_im, Complex.normSq,
      PiLp.inner_apply,
      Fin.sum_univ_three] <;> ring

private theorem raw_product (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    g * blochMatrix 1 x * gᴴ =
      ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix (denominator m (rotate c x))
        (numerator m (rotate c x)) := by
  dsimp only
  let c : ℍ[ℝ] := 1 - w₁ * w₂
  let m := (w₁ + w₂) * c⁻¹
  let f := spinFilter m
  let q := spinQ c
  rw [spin_factor w₁ w₂ h₁ h₂ hc, Matrix.conjTranspose_mul]
  calc
    _ = f * (q * blochMatrix 1 x * qᴴ) * fᴴ := by simp [f, q, m, c, Matrix.mul_assoc]
    _ = _ := by
      rw [show q * blochMatrix 1 x * qᴴ =
        ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix 1 (rotate c x) from raw_rotation c x hc]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      change ((Quaternion.normSq c : ℝ) : ℂ) •
        (spinFilter m * blochMatrix 1 (rotate c x) * (spinFilter m)ᴴ) = _
      rw [raw_filter]

private theorem outgoing_trace (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re = Quaternion.normSq c * denominator m (rotate c x) := by
  dsimp only
  rw [raw_product w₁ w₂ x h₁ h₂ hc, scale_blochMatrix, blochMatrix_trace, Complex.ofReal_re]

theorem outgoing_on_input (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (hc : 1 - w₁ * w₂ ≠ 0)
    (_hx : ‖x‖ ≤ 1)
    (ht : 0 < (Matrix.trace ((spinFilter w₁ * spinFilter w₂) * blochMatrix 1 x *
      (spinFilter w₁ * spinFilter w₂)ᴴ)).re) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let z := rotate c x
    blochFilter (spinFilter w₁ * spinFilter w₂) x =
      (denominator m z)⁻¹ • numerator m z := by
  dsimp only
  unfold blochFilter
  rw [raw_product w₁ w₂ x h₁ h₂ hc, scale_blochMatrix,
    blochMatrix_trace, Complex.ofReal_re, bloch_blochMatrix, smul_smul]
  have hn := Quaternion.normSq_ne_zero.mpr hc
  rw [outgoing_trace w₁ w₂ x h₁ h₂ hc] at ht
  have hd := right_ne_zero_of_mul (ne_of_gt ht)
  congr 1
  field_simp

end D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
