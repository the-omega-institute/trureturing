/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochCenter
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochCenter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-axis Pauli intertwining and the normalized center of ordered quaternion filters. -/

import D5.S3.Geometry.Hyperbolic.BlochBallKleinModel
import D5.S3.Geometry.Lorentz.QuaternionBoostFactor

/-! Apply the right factor first. The canonical Pauli sign fixes the spinor
identification: the right complex unit is k, and the filter axis is -k.
The filter with axis +k instead uses the negated half velocity in these coordinates. -/

open scoped Matrix Quaternion
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix blochMatrix_trace bloch_blochMatrix)
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter bloch_ball_hyperbolic)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.QuaternionBlochCenter

noncomputable section

abbrev BlochVec := EuclideanSpace ℝ (Fin 3)
abbrev SpinMat := Matrix (Fin 2) (Fin 2) ℂ

def xyz (q : ℍ[ℝ]) : BlochVec := WithLp.toLp 2 ![q.imI, q.imJ, q.imK]

/-- The canonical matrix of a single filter with imaginary half velocity. -/
def spinFilter (w : ℍ[ℝ]) : SpinMat := blochMatrix 2 ((2 : ℝ) • xyz w)

/-- Left Hamilton multiplication has vector coefficient `-Complex.I` in the Pauli basis. -/
def spinQ (q : ℍ[ℝ]) : SpinMat :=
  (q.re : ℂ) • (1 : SpinMat) - Complex.I • blochMatrix 0 ((2 : ℝ) • xyz q)

/-- The complex basis is `(-j, 1)` with the complex unit acting by right multiplication by k. -/
def spinCoords (q : ℍ[ℝ]) : Fin 2 → ℂ :=
  ![⟨-q.imJ, -q.imI⟩, ⟨q.re, q.imK⟩]

/-- The filter axis is the negative of the right complex unit. -/
def filterAxis : ℍ[ℝ] := ⟨0, 0, 0, -1⟩

private theorem filterAxis_sq : filterAxis * filterAxis = -1 := by
  ext <;> norm_num [filterAxis, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

theorem spinCoords_filter_neg_k (w q : ℍ[ℝ]) (hw : w.re = 0) :
    spinCoords (QuaternionBoostFactor.filter filterAxis w q) =
      (spinFilter w).mulVec (spinCoords q) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [QuaternionBoostFactor.filter, filterAxis, spinCoords, spinFilter, blochMatrix, xyz,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw] <;>
    ring

private theorem spinQ_mulVec (c q : ℍ[ℝ]) :
    (spinQ c).mulVec (spinCoords q) = spinCoords (c * q) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [spinQ, spinCoords, blochMatrix, xyz, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private theorem spinQ_gram (c : ℍ[ℝ]) :
    spinQ c * (spinQ c)ᴴ = ((Quaternion.normSq c : ℝ) : ℂ) • (1 : SpinMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinQ, blochMatrix, xyz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Quaternion.normSq_def', pow_two, Complex.div_re, Complex.div_im,
      Complex.normSq] <;> ring

private theorem spinFilter_gram (w : ℍ[ℝ]) (hw : w.re = 0) :
    spinFilter w * blochMatrix 1 0 * (spinFilter w)ᴴ =
      blochMatrix (1 + Quaternion.normSq w) ((2 : ℝ) • xyz w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinFilter, blochMatrix, xyz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Quaternion.normSq_def', hw, pow_two, Complex.div_re,
      Complex.div_im, Complex.normSq] <;> ring

private theorem center_matrix : blochMatrix 1 0 = ((1 / 2 : ℂ)) • (1 : SpinMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [blochMatrix]

private theorem scale_blochMatrix (r a : ℝ) (v : BlochVec) :
    (r : ℂ) • blochMatrix a v = blochMatrix (r * a) (r • v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix] <;> ring

private theorem outgoing_imaginary (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) :
    ((w₁ + w₂) * (1 - w₁ * w₂)⁻¹).re = 0 := by
  rw [Quaternion.inv_def, Algebra.mul_smul_comm, Quaternion.re_smul]
  have h : ((w₁ + w₂) * star (1 - w₁ * w₂)).re = 0 := by
    simp [h₁, h₂]
    ring
  rw [h, smul_zero]

private theorem spinCoords_surjective : Function.Surjective spinCoords := by
  intro v
  refine ⟨⟨(v 1).re, -(v 0).im, -(v 0).re, (v 1).im⟩, ?_⟩
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [spinCoords]

/-- The factor on the input side is the scaled rotation and the outgoing filter is on the left. -/
private theorem spin_factor (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    spinFilter w₁ * spinFilter w₂ = spinFilter m * spinQ c := by
  dsimp only
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨q, rfl⟩ := spinCoords_surjective v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, spinQ_mulVec,
    ← spinCoords_filter_neg_k _ _ h₂, ← spinCoords_filter_neg_k _ _ h₁,
    ← spinCoords_filter_neg_k _ _ (outgoing_imaginary _ _ h₁ h₂)]
  rw [QuaternionBoostFactor.ordered_outgoing_factor filterAxis w₁ w₂ q filterAxis_sq hc]

/-- Raw action on the canonical center. The trace retains the scale of the input-side factor. -/
private theorem raw_center (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    g * blochMatrix 1 0 * gᴴ =
      blochMatrix (Quaternion.normSq c * (1 + Quaternion.normSq m))
        ((2 * Quaternion.normSq c : ℝ) • xyz m) := by
  dsimp only
  let c := 1 - w₁ * w₂
  let m := (w₁ + w₂) * c⁻¹
  let g := spinFilter m
  rw [spin_factor w₁ w₂ h₁ h₂ hc]
  change (g * spinQ c) * blochMatrix 1 0 * (g * spinQ c)ᴴ = _
  have hs : spinQ c * blochMatrix 1 0 * (spinQ c)ᴴ =
      ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix 1 0 := by
    rw [center_matrix, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, spinQ_gram, smul_comm]
  calc
    _ = g * (spinQ c * blochMatrix 1 0 * (spinQ c)ᴴ) * gᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hs, Matrix.mul_smul, Matrix.smul_mul,
        spinFilter_gram m (outgoing_imaginary _ _ h₁ h₂), scale_blochMatrix]
      congr 1
      rw [smul_smul, mul_comm (Quaternion.normSq c) 2]

/-- Apply the Pauli filters in order, with `w₂` first. At the canonical center the
normalized output is the right-quotient readout. Here the Pauli filter represents the
quaternion operator with axis `filterAxis = -k` in `spinCoords`. -/
theorem outgoing_center (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hc : 1 - w₁ * w₂ ≠ 0) :
    let m := (w₁ + w₂) * (1 - w₁ * w₂)⁻¹
    blochFilter (spinFilter w₁ * spinFilter w₂) 0 =
      (2 / (1 + Quaternion.normSq m) : ℝ) • xyz m := by
  dsimp only
  let c := 1 - w₁ * w₂
  let m := (w₁ + w₂) * c⁻¹
  have hd : Quaternion.normSq c ≠ 0 := Quaternion.normSq_ne_zero.mpr hc
  unfold blochFilter
  rw [raw_center w₁ w₂ h₁ h₂ hc, blochMatrix_trace, Complex.ofReal_re,
    bloch_blochMatrix, smul_smul]
  change ((Quaternion.normSq c * (1 + Quaternion.normSq m))⁻¹ *
    (2 * Quaternion.normSq c)) • xyz m = _
  congr 1
  field_simp
  rfl

/-- The middle normalization is legal for every imaginary input at the center. -/
theorem outgoing_center_seq (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hc : 1 - w₁ * w₂ ≠ 0) :
    let m := (w₁ + w₂) * (1 - w₁ * w₂)⁻¹
    blochFilter (spinFilter w₁) (blochFilter (spinFilter w₂) 0) =
      (2 / (1 + Quaternion.normSq m) : ℝ) • xyz m := by
  dsimp only
  rw [bloch_ball_hyperbolic.2.2.1 _ _ _ ?_, outgoing_center w₁ w₂ h₁ h₂ hc]
  rw [spinFilter_gram _ h₂, blochMatrix_trace, Complex.ofReal_re]
  have h : 0 ≤ Quaternion.normSq w₂ := Quaternion.normSq_nonneg
  positivity

end

end D5.S3.Geometry.Lorentz.QuaternionBlochCenter
