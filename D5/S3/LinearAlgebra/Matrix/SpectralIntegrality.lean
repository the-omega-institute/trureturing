/- GID: D5/S3/LinearAlgebra/Matrix/SpectralIntegrality
   generality: G
   mirror-B: none(waiver:covered-by-prime-power-spectrum-and-divisibility-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs]
   utility: none
   digest: Integrality of eigenvalues of integer matrices and divisibility of integral ratios. -/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum

/-! Algebraic integrality for spectra of finite integer matrices and their rational eigenvalues. -/

set_option autoImplicit false

open Matrix Polynomial

namespace D5.S3.LinearAlgebra.Matrix.SpectralIntegrality

variable {n K : Type*} [Fintype n] [DecidableEq n]
variable [Field K] [CharZero K]

omit [CharZero K] in
/-- An eigenvalue of a scalar-extended integer matrix is integral over the integers. -/
theorem integral_spectrum_integer_matrix (C : Matrix n n ℤ)
    {a : K} (ha : a ∈ spectrum K (C.map (Int.castRingHom K))) :
    IsIntegral ℤ a := by
  have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha
  rw [Matrix.charpoly_map] at h
  exact ⟨C.charpoly, C.charpoly_monic, by
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h⟩

private theorem integer_of_rational_integral {q : ℚ} (hq : IsIntegral ℤ (q : K)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  exact IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hq)

/-- An integral ratio of integers with nonzero denominator gives integer divisibility. -/
theorem rational_divisibility {x y : ℤ} (hy : y ≠ 0)
    (h : IsIntegral ℤ ((x : K) / (y : K))) : y ∣ x := by
  have h' : IsIntegral ℤ (((x : ℚ) / (y : ℚ) : ℚ) : K) := by
    simpa using h
  obtain ⟨z, hz⟩ := integer_of_rational_integral h'
  refine ⟨z, ?_⟩
  have hz' := (eq_div_iff (by exact_mod_cast hy : (y : ℚ) ≠ 0)).mp hz
  exact_mod_cast (show (x : ℚ) = (y : ℚ) * (z : ℚ) by rw [mul_comm, hz'])

end D5.S3.LinearAlgebra.Matrix.SpectralIntegrality
