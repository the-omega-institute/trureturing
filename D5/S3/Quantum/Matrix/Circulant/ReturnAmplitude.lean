/- GID: D5/S3/Quantum/Matrix/Circulant/ReturnAmplitude
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Circulant/ReturnAmplitude
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each Fourier mode contributes equal weight to the diagonal of a circulant exponential. -/

import D5.S3.Quantum.Dynamics.PolygonalFourierCouplings
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The diagonal of a circulant matrix exponential -/

open Matrix
open scoped BigOperators Matrix

namespace D5.S3.Quantum.Matrix.Circulant

open Dynamics.PolygonalFourierCouplings
  (transform transform_unitary spectralValue circulant_spectral)

/-- The Fourier matrix gives each eigenmode weight `1 / n` at every vertex. -/
theorem exp_diagonal_entry (n : ℕ) [NeZero n] (b : ZMod n → ℂ) (c : ℂ) (u : ZMod n) :
    NormedSpace.exp (c • Matrix.circulant b) u u =
      (n : ℂ)⁻¹ * ∑ j : ZMod n, Complex.exp (c * spectralValue n b j) := by
  let U := transform n
  have hu : U * Uᴴ = 1 := transform_unitary n
  have hU : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ, hu⟩
  have hi : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hu
  have hleft : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  let v : ZMod n → ℂ := fun j => c * spectralValue n b j
  have hs : U * (c • Matrix.circulant b) = Matrix.diagonal v * U := by
    rw [Matrix.mul_smul, circulant_spectral, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
    rfl
  have hdiag : c • Matrix.circulant b = U⁻¹ * Matrix.diagonal v * U := by
    rw [Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, hi, hleft, Matrix.one_mul]
  rw [hdiag, Matrix.exp_conj' _ _ hU, Matrix.exp_diagonal, hi, Matrix.mul_assoc, Matrix.mul_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  have hn : ‖U j u‖ = (Real.sqrt n)⁻¹ := by
    simp [U, transform, ZMod.stdAddChar_apply, one_div]
  simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  calc
    _ = (star (U j u) * U j u) * Complex.exp (v j) := by ring
    _ = _ := by
      rw [Complex.star_def, Complex.conj_mul', hn]
      congr 1
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        Complex.ofReal_inv, Complex.ofReal_natCast]

end D5.S3.Quantum.Matrix.Circulant
