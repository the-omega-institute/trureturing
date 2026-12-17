/- GID: D5/S3/LinearAlgebra/Matrix/IntegralShellGramDivisor
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/IntegralShellGramDivisor
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Integral maximal minors certify divisibility and the nonzero Gram size. -/

import D5.S3.Quantum.Schatten.CompoundMatrices
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Arithmetic lower bounds for the common Gram determinant in integral ray shells. -/

open scoped BigOperators Matrix

namespace D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor

/-- A common divisor of all maximal row minors gives square divisibility of
 the Gram determinant. A nonzero minor also gives a lower bound by that square. -/
theorem gram_divisor_and_size {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {r : ℕ} (A : Matrix ι (Fin r) ℤ) (d : ℤ)
    (hd : ∀ S : {S : Finset ι // S.card = r},
      d ∣ (A.submatrix (S.val.orderEmbOfFin S.property) id).det) :
    d^2 ∣ (Aᵀ * A).det ∧
      ((∃ S : {S : Finset ι // S.card = r},
        (A.submatrix (S.val.orderEmbOfFin S.property) id).det ≠ 0) →
        d^2 ≤ (Aᵀ * A).det) := by
  classical
  let minor : {S : Finset ι // S.card = r} → ℤ :=
    fun S => (A.submatrix (S.val.orderEmbOfFin S.property) id).det
  have hGram : (Aᵀ * A).det = ∑ S, (minor S)^2 := by
    simpa only [minor, ← Matrix.transpose_submatrix, Matrix.det_transpose, pow_two]
      using (cauchyBinet Aᵀ A)
  rw [hGram]
  constructor
  · exact Finset.dvd_sum (fun S _ => pow_dvd_pow_of_dvd (hd S) 2)
  · rintro ⟨S, hS⟩
    obtain ⟨k, hk⟩ : d ∣ minor S := hd S
    have hk₀ : k ≠ 0 := by
      intro hz
      exact hS (show minor S = 0 by rw [hk, hz, mul_zero])
    have hk₂ : (1 : ℤ) ≤ k^2 := by
      have hcases : k ≤ -1 ∨ 1 ≤ k := by omega
      rcases hcases with hneg | hpos
      · have h := mul_nonneg (show 0 ≤ -k-1 by omega) (show 0 ≤ -k+1 by omega)
        nlinarith only [h]
      · have h := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k+1 by omega)
        nlinarith only [h]
    calc
      d^2 ≤ d^2 * k^2 := by
        simpa using mul_le_mul_of_nonneg_left hk₂ (sq_nonneg d)
      _ = (minor S)^2 := by rw [hk]; ring
      _ ≤ ∑ S, (minor S)^2 :=
        Finset.single_le_sum (fun T _ => sq_nonneg (minor T)) (Finset.mem_univ S)

end D5.S3.LinearAlgebra.Matrix.IntegralShellGramDivisor
