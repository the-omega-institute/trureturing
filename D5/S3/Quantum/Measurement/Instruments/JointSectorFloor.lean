/- GID: D5/S3/Quantum/Measurement/Instruments/JointSectorFloor
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/JointSectorFloor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Supported inverse-root congruence computes the largest operator floor of a positive calibration probe. -/

import D5.S3.Quantum.Lieb.SupportPerspectiveTransformer
import D5.S3.Quantum.Lieb.PositiveMapJensen

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Recovery.SpectralTransposeRecovery
open D5.S3.Quantum.Lieb.SupportPerspectiveTransport
open D5.S3.Quantum.Lieb.SupportPerspectiveTransformer
open D5.S3.Quantum.Lieb.PositiveMapJensen

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.JointSectorFloor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An ambient sector floor is determined by supported inverse-root congruence. -/
private theorem floor_iff (X P : Matrix n n ℂ) (hX : X.PosSemidef) (hP : P.PosSemidef)
    (hSP : spectralSupport X * P = P) (hPS : P * spectralSupport X = P)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    lambda • P ≤ X ↔ lambda * ‖spectralInverseSqrt X * P * spectralInverseSqrt X‖ ≤ 1 := by
  let R := CFC.sqrt X
  let W := spectralInverseSqrt X
  let S := spectralSupport X
  change lambda • P ≤ X ↔ lambda * ‖W * P * W‖ ≤ 1
  obtain ⟨hR, hW, hS, hSS, _, hRS, _, hWXW⟩ := spectral_sqrt_normalization X hX
  obtain ⟨hRW, hWR, _, _⟩ := spectral_sqrt_inverse_products X hX
  change Rᴴ = R at hR
  change Wᴴ = W at hW
  change Sᴴ = S at hS
  change S * S = S at hSS
  change R * S = R at hRS
  change W * X * W = S at hWXW
  change R * W = S at hRW
  change W * R = S at hWR
  have hSI : S ≤ 1 := by
    apply Matrix.le_iff.mpr
    have hGram : (1 - S)ᴴ * (1 - S) = 1 - S := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSS]
      abel
    rw [← hGram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hZ : (W * P * W).PosSemidef := by
    simpa only [hW] using hP.conjTranspose_mul_mul_same W
  have hnorm : lambda * ‖W * P * W‖ ≤ 1 ↔ lambda • (W * P * W) ≤ 1 := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlambda] using
      CStarAlgebra.norm_le_one_iff_of_nonneg (lambda • (W * P * W)) (hZ.smul hlambda).nonneg
  rw [hnorm]
  constructor
  · intro h
    have h' := congruence_mono h W
    rw [hW, Matrix.mul_smul, Matrix.smul_mul, hWXW] at h'
    exact h'.trans hSI
  · intro h
    have h' := congruence_mono h R
    rw [hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h'
    have hRP : R * (W * P * W) * R = P := by
      calc
        R * (W * P * W) * R = (R * W) * P * (W * R) := by simp only [Matrix.mul_assoc]
        _ = P := by rw [hRW, hWR, hSP, hPS]
    rw [hRP] at h'
    simpa only [R, CFC.sqrt_mul_sqrt_self X hX.nonneg] using h'

/-- The largest floor of a nonzero supported positive probe is an inverse norm. -/
theorem greatest_supported_floor (X P : Matrix n n ℂ) (hX : X.PosSemidef) (hP : P.PosSemidef)
    (hP0 : P ≠ 0) (hSP : spectralSupport X * P = P) (hPS : P * spectralSupport X = P) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ x • P ≤ X}
      ‖spectralInverseSqrt X * P * spectralInverseSqrt X‖⁻¹ := by
  let W := spectralInverseSqrt X
  let Z := W * P * W
  have hZ0 : Z ≠ 0 := by
    intro hzero
    obtain ⟨hRW, hWR, _, _⟩ := spectral_sqrt_inverse_products X hX
    have hreconstruct : CFC.sqrt X * Z * CFC.sqrt X = P := by
      calc
        CFC.sqrt X * Z * CFC.sqrt X =
            (CFC.sqrt X * W) * P * (W * CFC.sqrt X) := by
          simp only [Z, Matrix.mul_assoc]
        _ = P := by rw [hRW, hWR, hSP, hPS]
    exact hP0 (by simpa only [hzero, Matrix.mul_zero, Matrix.zero_mul] using hreconstruct.symm)
  have hpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  have hinv : 0 ≤ ‖Z‖⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
  refine ⟨⟨hinv, (floor_iff X P hX hP hSP hPS _ hinv).2 ?_⟩, ?_⟩
  · change ‖Z‖⁻¹ * ‖Z‖ ≤ (1 : ℝ)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)]
  · intro x hx
    obtain ⟨hx0, hxX⟩ := hx
    have hxe := (floor_iff X P hX hP hSP hPS x hx0).1 hxX
    exact (le_div_iff₀ hpos).2 hxe |>.trans_eq (one_div ‖Z‖)

end D5.S3.Quantum.Measurement.Instruments.JointSectorFloor

#print axioms D5.S3.Quantum.Measurement.Instruments.JointSectorFloor.greatest_supported_floor
