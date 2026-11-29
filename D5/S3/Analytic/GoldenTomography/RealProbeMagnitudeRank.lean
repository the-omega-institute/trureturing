/- GID: D5/S3/Analytic/GoldenTomography/RealProbeMagnitudeRank
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/RealProbeMagnitudeRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Real-vector quadratic readings and entry magnitudes can agree for singular and invertible Hermitian residues. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.GoldenTomography.RealProbeMagnitudeRank

open Matrix

/-- A four-port residue with a purely imaginary off-diagonal block. -/
def residue (sign : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![2, 0, Complex.I, sign * Complex.I;
     0, 2, Complex.I, Complex.I;
     -Complex.I, -Complex.I, 2, 0;
     -(sign * Complex.I), -Complex.I, 0, 2].map (· / 16)

/-- The scalar reading with the same vector on input and readout. -/
def reading (R : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) : ℂ :=
  dotProduct (fun i => star (v i)) (R *ᵥ v)

private theorem determinant_values :
    (residue 1).det = 0 ∧ (residue (-1)).det = 1 / 16384 := by
  constructor <;> rw [Matrix.det_succ_row_zero] <;> apply Complex.ext <;>
    norm_num [Matrix.det_fin_three, Fin.sum_univ_succ,
      Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ, residue,
      Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

/-- A singular and an invertible residue agree on every real-vector quadratic reading and
on every squared entry magnitude. A complex vector detects the changed phase. -/
theorem real_probe_magnitude_rank_obstruction :
    (∀ v : Fin 4 → ℝ,
      reading (residue 1) (fun i => (v i : ℂ)) =
        reading (residue (-1)) (fun i => (v i : ℂ))) ∧
    (∀ i j, Complex.normSq (residue 1 i j) = Complex.normSq (residue (-1) i j)) ∧
    (residue 1).det = 0 ∧ (residue (-1)).det = 1 / 16384 ∧
    reading (residue 1) ![1, 0, 0, Complex.I] = 1 / 8 ∧
    reading (residue (-1)) ![1, 0, 0, Complex.I] = 3 / 8 := by
  refine ⟨?_, ?_, determinant_values.1, determinant_values.2, ?_, ?_⟩
  · intro v
    simp [reading, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, residue] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [residue, Complex.normSq_apply,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  all_goals
    apply Complex.ext <;>
      norm_num [reading, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, residue,
        Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

end D5.S3.Analytic.GoldenTomography.RealProbeMagnitudeRank
