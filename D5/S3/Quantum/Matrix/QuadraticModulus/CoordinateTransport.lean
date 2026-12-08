/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/CoordinateTransport
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/CoordinateTransport
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Every source coordinate change transports its entire modulus, test and trace pairing. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.TupleReplacement

/-!
# Full coordinate transport

The same unitary conjugation acts on the actual source and its modulus;
the inverse conjugation acts on the full price/test. No scalar support or
coupling entry is transported independently of these paired data.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem sqrt_conjStarAlgAut (U : Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) (hA : 0 ≤ A) :
    CFC.sqrt (Matrix.conjStarAlgAut ℂ _ U A) =
      Matrix.conjStarAlgAut ℂ _ U (CFC.sqrt A) := by
  apply CFC.sqrt_unique
  · rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA]
  · simpa only [Matrix.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      ((CFC.sqrt_nonneg A).posSemidef.mul_mul_conjTranspose_same
        (U : Matrix n n ℂ)).nonneg

/-- The actual quadratic modulus is transported by the SAME unitary,
including singular and zero originals. -/
theorem quadraticModulus_conjugate (U : Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    quadraticModulus (Matrix.conjStarAlgAut ℂ _ U A) =
      Matrix.conjStarAlgAut ℂ _ U (quadraticModulus A) := by
  let φ := Matrix.conjStarAlgAut ℂ _ U
  have hs : (1 / 2 : ℂ) • ((φ A)ᴴ * φ A + φ A * (φ A)ᴴ) =
      φ ((1 / 2 : ℂ) • (Aᴴ * A + A * Aᴴ)) := by
    simp only [map_smul, map_add, map_mul, map_star, ← Matrix.star_eq_conjTranspose]
  have hA : 0 ≤ (1 / 2 : ℂ) • (Aᴴ * A + A * Aᴴ) := by
    apply smul_nonneg (by norm_num : (0 : ℂ) ≤ 1 / 2)
    exact add_nonneg
      (by simpa only [Matrix.star_eq_conjTranspose] using star_mul_self_nonneg A)
      (by simpa only [Matrix.star_eq_conjTranspose] using mul_star_self_nonneg A)
  unfold quadraticModulus
  rw [hs, sqrt_conjStarAlgAut U _ hA]

/-- Trace is unchanged when the entire matrix is carried to new coordinates. -/
theorem trace_conjugate (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (Matrix.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Matrix.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- The inverse-transported full test has EXACTLY the original pairing.
This is valid for the full complex trace, before taking real parts. -/
theorem trace_test_conjugate (U : Matrix.unitaryGroup n ℂ)
    (E H : Matrix n n ℂ) :
    (E * Matrix.conjStarAlgAut ℂ _ U H).trace =
      ((Matrix.conjStarAlgAut ℂ _ U).symm E * H).trace := by
  let φ := Matrix.conjStarAlgAut ℂ _ U
  calc
    _ = (φ (φ.symm E * H)).trace := by rw [map_mul, φ.apply_symm_apply]
    _ = _ := trace_conjugate U _

/-- Full tests and actual Hermitian components remain Hermitian under the
same coordinate transformation. -/
theorem isHermitian_conjugate (U : Matrix.unitaryGroup n ℂ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (Matrix.conjStarAlgAut ℂ _ U H).IsHermitian := by
  change star (Matrix.conjStarAlgAut ℂ _ U H) = _
  rw [← map_star]
  exact congrArg (Matrix.conjStarAlgAut ℂ _ U) hH

end D5.S3.Quantum.Matrix.QuadraticModulus
