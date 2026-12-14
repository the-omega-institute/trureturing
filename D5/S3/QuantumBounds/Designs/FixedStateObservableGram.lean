/- GID: D5/S3/QuantumBounds/Designs/FixedStateObservableGram
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/FixedStateObservableGram
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Centered covariance and alternating Gram forms of Hermitian observables. -/

import D5.S3.Quantum.GNSMatrix
import D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition

/-! The centered trace pairing factors through the fixed density state's GNS image. -/

noncomputable section

open Matrix
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.Frobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs.FixedStateObservableGram

open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)
open D5.S3.Quantum.GNSMatrix (gns_matrix_identity)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Ordinary matrix underlying the density state. -/
def densityMatrix (ρ : DensityState d) : Matrix d d ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.1

private theorem density_pos (ρ : DensityState d) : (densityMatrix ρ).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.2.1

/-- Trace centering at one fixed density state. -/
def centered (ρ : DensityState d) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  A - (densityMatrix ρ * A).trace • (1 : Matrix d d ℂ)

/-- Image of an observable under the centered GNS map. -/
def gnsVector (ρ : DensityState d) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  centered ρ A * CFC.sqrt (densityMatrix ρ)

/-- The complex trace pairing whose real and imaginary parts define the Gram forms. -/
def pairing (ρ : DensityState d) (A B : Matrix d d ℂ) : ℂ :=
  (densityMatrix ρ * (centered ρ A * centered ρ B)).trace

/-- The covariance matrix of a family at the fixed state. -/
def covariance {ι : Type*} (ρ : DensityState d) (A : ι → Matrix d d ℂ) : Matrix ι ι ℝ :=
  fun i j => (pairing ρ (A i) (A j)).re

/-- The alternating matrix of a family at the fixed state. -/
def alternating {ι : Type*} (ρ : DensityState d) (A : ι → Matrix d d ℂ) : Matrix ι ι ℝ :=
  fun i j => (pairing ρ (A i) (A j)).im

private theorem centered_hermitian (ρ : DensityState d) {A : Matrix d d ℂ}
    (hA : A.IsHermitian) : (centered ρ A).IsHermitian := by
  have hReal : star ((densityMatrix ρ * A).trace) = (densityMatrix ρ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, (density_pos ρ).isHermitian.eq,
      hA.eq, trace_mul_comm]
  change (centered ρ A)ᴴ = centered ρ A
  rw [centered, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq, hReal]

private theorem pairing_gns (ρ : DensityState d) {A B : Matrix d d ℂ} (hA : A.IsHermitian) :
    pairing ρ A B = ((gnsVector ρ A)ᴴ * gnsVector ρ B).trace := by
  let R := CFC.sqrt (densityMatrix ρ)
  have hStar : Rᴴ = R := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (CFC.sqrt_nonneg (densityMatrix ρ)).isSelfAdjoint.star_eq
  change _ = ((centered ρ A * R)ᴴ * (centered ρ B * R)).trace
  rw [conjTranspose_mul, hStar, (centered_hermitian ρ hA).eq]
  calc
    pairing ρ A B = (R * R * (centered ρ A * centered ρ B)).trace := by
      rw [CFC.sqrt_mul_sqrt_self (densityMatrix ρ) (density_pos ρ).nonneg]
      rfl
    _ = ((R * centered ρ A) * (centered ρ B * R)).trace := by
      calc
        (R * R * (centered ρ A * centered ρ B)).trace =
            (R * (centered ρ A * centered ρ B) * R).trace :=
          (trace_mul_cycle R (centered ρ A * centered ρ B) R).symm
        _ = _ := by simp only [Matrix.mul_assoc]

private theorem centered_commutator (ρ : DensityState d) (A B : Matrix d d ℂ) :
    centered ρ A * centered ρ B - centered ρ B * centered ρ A = A * B - B * A := by
  simp only [centered, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  module

/-- One GNS inner product supplies covariance and the expected commutator.
The centered variance is zero exactly when the corresponding GNS vector vanishes. -/
theorem fixed_state_gram_identities (ρ : DensityState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    pairing ρ A B = ((gnsVector ρ A)ᴴ * gnsVector ρ B).trace ∧
      (densityMatrix ρ * (A * B - B * A)).trace =
        (2 * Complex.I) * ((pairing ρ A B).im : ℂ) ∧
      (pairing ρ A A).re = ‖gnsVector ρ A‖ ^ 2 ∧
      ((pairing ρ A A).re = 0 ↔ gnsVector ρ A = 0) := by
  have hAB := pairing_gns ρ (B := B) hA
  have hBA := pairing_gns ρ (B := A) hB
  have hConj : star (pairing ρ A B) = pairing ρ B A := by
    rw [hAB, hBA, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hComm : (densityMatrix ρ * (A * B - B * A)).trace =
      pairing ρ A B - pairing ρ B A := by
    rw [← centered_commutator ρ A B, Matrix.mul_sub, trace_sub]
    rfl
  have hVariance : (pairing ρ A A).re = ‖gnsVector ρ A‖ ^ 2 := by
    have h := gns_matrix_identity (densityMatrix ρ) (centered ρ A) (density_pos ρ) ρ.2.2
    rw [(centered_hermitian ρ hA).eq, Matrix.mul_assoc] at h
    simpa only [pairing, gnsVector, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re h
  refine ⟨hAB, ?_, hVariance, ?_⟩
  · rw [hComm, ← hConj]
    change _ - (starRingEnd ℂ) (pairing ρ A B) = _
    rw [Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · rw [hVariance, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero]

/-- Covariance and alternating matrices of Hermitian observables are the real and
imaginary parts of the same centered GNS Gram matrix. -/
theorem fixed_state_joint_gram {ι : Type*} (ρ : DensityState d) (A : ι → Matrix d d ℂ)
    (hA : ∀ i, (A i).IsHermitian) :
    let Z : Matrix ι ι ℂ := fun i j => ((gnsVector ρ (A i))ᴴ * gnsVector ρ (A j)).trace
    covariance ρ A = Z.map Complex.re ∧ alternating ρ A = Z.map Complex.im := by
  constructor
  · exact Matrix.ext fun i j => congrArg Complex.re (pairing_gns ρ (hA i))
  · exact Matrix.ext fun i j => congrArg Complex.im (pairing_gns ρ (hA i))

end D5.S3.QuantumBounds.Designs.FixedStateObservableGram
