/- GID: D5/S3/Constants/Moments/MatharHankelTransform
   generality: I
   mirror-B: D5/B/S3/Constants/Moments/MatharHankelTransform
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [lit/oeis-A127276, lit/oeis-A178987]
   utility: none
   digest: Mathar's A127276 moments and the exact determinant target.
-/

import D5.S3.Constants.Moments.HankelJacobiDeterminant
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators

namespace D5.S3.Constants.Moments.MatharHankelTransform

/- The source records are OEIS A127275 (moments), A127276 (the determinant
conjecture), and A178987 (the equivalent difference formula).  A127276
attributes the formula to R. J. Mathar, 11 December 2010. -/

/-- The field-valued moment sequence from A127275, with the `k = 0` value
written without truncated subtraction. -/
def moment (k : Nat) : Real :=
  (Nat.choose (2 * k) k : Real) +
    (((if k = 0 then 1 else 0 : Nat) : Real) - (4 : Real) ^ k) / 4

/-- Mathar's Hankel matrix, using the repository's canonical indexing. -/
def matrix (n : Nat) : Matrix (Fin (n + 1)) (Fin (n + 1)) Real :=
  D5.S3.Constants.Moments.HankelJacobiDeterminant.hankelMatrix moment n

/-- The determinant sequence in the A127276 conjecture. -/
def determinant (n : Nat) : Real :=
  D5.S3.Constants.Moments.HankelJacobiDeterminant.hankelDet moment n

/-- The claimed closed form, expressed at every natural index. -/
def closed (n : Nat) : Real :=
  (2 : Real) ^ n * (1 - (n : Real) * (n + 1) / 4)

theorem moment_zero : moment 0 = 1 := by
  norm_num [moment]

theorem moment_one : moment 1 = 1 := by
  norm_num [moment]

theorem matrix_zero : matrix 0 = !![1] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [matrix, moment, HankelJacobiDeterminant.hankelMatrix]

theorem determinant_zero : determinant 0 = 1 := by
  simp [determinant, matrix, HankelJacobiDeterminant.hankelDet,
    HankelJacobiDeterminant.hankelMatrix, moment]

theorem determinant_one : determinant 1 = 1 := by
  rw [determinant, HankelJacobiDeterminant.hankelDet,
    Matrix.det_fin_two]
  norm_num [HankelJacobiDeterminant.hankelMatrix, moment]

theorem closed_zero : closed 0 = 1 := by
  norm_num [closed]

theorem closed_one : closed 1 = 1 := by
  norm_num [closed]

theorem boundary_formula : determinant 0 = closed 0 ∧ determinant 1 = closed 1 := by
  exact ⟨determinant_zero.trans closed_zero.symm, determinant_one.trans closed_one.symm⟩

/-- The coefficient sequence occurring in the conjectured ordinary generating
function.  This is kept separate from `determinant` until the universal
determinant connection is proved. -/
def closedSeries : PowerSeries Real := PowerSeries.mk closed

private def geometric : PowerSeries Real :=
  PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1

private theorem geometric_coeff (n : Nat) :
    PowerSeries.coeff n geometric = (2 : Real) ^ n := by
  simp [geometric, PowerSeries.invOfUnit, PowerSeries.coeff_mk]

private theorem closed_coeff (n : Nat) :
    PowerSeries.coeff n closedSeries =
      (2 : Real) ^ n - (n : Real) * (n + 1) * (2 : Real) ^ n / 4 := by
  simp [closedSeries, closed]

/- The next theorem is the exact generating-function identity for the closed
form coefficients.  The missing Stage-A bridge is the equality
`determinant = closed` for all n. -/
theorem closed_generating_function :
    closedSeries =
      (1 - 4 * PowerSeries.X) * (1 - PowerSeries.X) *
        PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 3 := by
  ext n
  simp [closedSeries, closed, geometric]

end D5.S3.Constants.Moments.MatharHankelTransform

