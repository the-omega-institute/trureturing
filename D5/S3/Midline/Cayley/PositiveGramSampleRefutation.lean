/- GID: D5/S3/Midline/Cayley/PositiveGramSampleRefutation
   generality: I
   mirror-B: D5/B/S3/Midline/Cayley/PositiveGramSampleRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Midline/Cayley/PositiveGramSampleRefutation.claim; result=D5/S3/Midline/Cayley/PositiveGramSampleRefutation.result; claim=D5/S3/Midline/Cayley/PositiveGramSampleRefutation.claim
   digest: Trace, determinant and one resolvent sample do not determine a positive Gram's inverse trace. -/

import OmegaMath.LinearAlgebra.Matrix.CubicResolvent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Positive Gram data can lose spectral information

The positive diagonal spectra `(1,6,6)` and `(2,2,9)` have trace `13`,
determinant `36`, and shifted inverse trace `2/3` at shift `3/2`, but their
inverse traces are `4/3` and `10/9`. The general cubic resolvent classification
explains the common shifted reading: this shift satisfies the blind equation
`P = S*a^2 + 2*a^3` for `S=13`, `P=36`.

These are actual positive definite matrices, with the ordinary nonsingular
matrix inverse. The result refutes sufficiency of the listed scalar readings;
it neither identifies these matrices with arithmetic theta lifts nor asserts
any equivalence with the Riemann hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Midline.Cayley.PositiveGramSampleRefutation

open Omega.CubicResolvent

/-- The proposed sufficiency of trace, determinant and one resolvent sample
for the first inverse moment of a positive definite three-dimensional matrix. -/
def claim : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
    A.PosDef → B.PosDef →
    Matrix.trace A = Matrix.trace B → Matrix.det A = Matrix.det B →
    Matrix.trace ((A + (3/2 : ℝ) • 1)⁻¹) =
      Matrix.trace ((B + (3/2 : ℝ) • 1)⁻¹) →
    Matrix.trace A⁻¹ = Matrix.trace B⁻¹

/-- Equal positive-Gram scalar readings need not determine the inverse trace. -/
theorem result : ¬ claim := by
  intro h
  let x : Fin 3 → ℝ := ![1, 6, 6]
  let y : Fin 3 → ℝ := ![2, 2, 9]
  have hx : ∀ i, 0 < x i := by intro i; fin_cases i <;> norm_num [x]
  have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> norm_num [y]
  have hS : spectralSum x = spectralSum y := by norm_num [spectralSum, x, y]
  have hP : spectralProduct x = spectralProduct y := by norm_num [spectralProduct, x, y]
  have hrx : shiftedProduct x (3/2) ≠ 0 := by norm_num [shiftedProduct, x]
  have hry : shiftedProduct y (3/2) ≠ 0 := by norm_num [shiftedProduct, y]
  have hsample :
      Matrix.trace ((Matrix.diagonal x + (3/2 : ℝ) • 1)⁻¹) =
        Matrix.trace ((Matrix.diagonal y + (3/2 : ℝ) • 1)⁻¹) := by
    rw [diagonal_shift_inv_trace x _ hrx, diagonal_shift_inv_trace y _ hry]
    apply (trace_eq_iff x y (3/2) hrx hry hS hP).2
    right
    norm_num [spectralProduct, spectralSum, x]
  have hbad := h (Matrix.diagonal x) (Matrix.diagonal y)
    (Matrix.posDef_diagonal_iff.mpr hx) (Matrix.posDef_diagonal_iff.mpr hy)
    (by norm_num [Matrix.trace_diagonal, Fin.sum_univ_succ, x, y])
    (by norm_num [Matrix.det_diagonal, Fin.prod_univ_succ, x, y]) hsample
  rw [diagonal_inv_trace x (fun i => (hx i).ne'),
    diagonal_inv_trace y (fun i => (hy i).ne')] at hbad
  norm_num [resolventTrace, x, y] at hbad

end D5.S3.Midline.Cayley.PositiveGramSampleRefutation
