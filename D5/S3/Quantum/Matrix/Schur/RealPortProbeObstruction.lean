/- GID: D5/S3/Quantum/Matrix/Schur/RealPortProbeObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Schur/RealPortProbeObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Matrix/Schur/RealPortProbeObstruction.claim; result=D5.S3.Quantum.Matrix.Schur.RealPortProbeObstruction.result; claim=D5.S3.Quantum.Matrix.Schur.RealPortProbeObstruction.claim
   digest: Real port probes can miss complex residue rank at a common known zero pole. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

/-! The quadratic observations of a two-port Schur response at a single known zero pole. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace D5.S3.Quantum.Matrix.Schur.RealPortProbeObstruction

/-- Squared coupling norm is bounded by the trace of the Gram residue. -/
def admissible (R : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∃ n : ℕ, ∃ B : Matrix (Fin n) (Fin 2) ℂ, B.conjTranspose * B = R) ∧
    (Matrix.trace R).re < 1

/-- The real quadratic reading at clock `x` of the response `R/x`. -/
def reading (R : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) (a b : ℂ) : ℝ :=
  (star a * (R 0 0 * a + R 0 1 * b) + star b * (R 1 0 * a + R 1 1 * b)).re / x

/-- Proposed recovery of the full residue rank from all real probes at all nonzero real clocks. -/
def claim : Prop :=
  ∀ R T : Matrix (Fin 2) (Fin 2) ℂ, admissible R → admissible T →
    (∀ x : ℝ, x ≠ 0 → ∀ a b : ℝ, reading R x a b = reading T x a b) →
    R.rank = T.rank

private def oneRow : Matrix (Fin 1) (Fin 2) ℂ := !![1 / 4, Complex.I / 4]

private def twoRows : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 4, 0; 0, 1 / 4]

private theorem oneRow_gram :
    oneRow.conjTranspose * oneRow = !![1 / 16, Complex.I / 16; -Complex.I / 16, 1 / 16] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [oneRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Fin.sum_univ_one, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem twoRows_gram :
    twoRows.conjTranspose * twoRows = !![1 / 16, 0; 0, 1 / 16] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [twoRows, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

/-- Two Gram residues with distinct ranks have identical quadratic readings on real probes. -/
theorem result : ¬ claim := by
  intro recover
  have hOne : admissible (oneRow.conjTranspose * oneRow) := by
    refine ⟨⟨1, oneRow, rfl⟩, ?_⟩
    rw [oneRow_gram, Matrix.trace_fin_two_of]
    norm_num [Complex.add_re, Complex.div_re, Complex.normSq_apply]
  have hTwo : admissible (twoRows.conjTranspose * twoRows) := by
    refine ⟨⟨2, twoRows, rfl⟩, ?_⟩
    rw [twoRows_gram, Matrix.trace_fin_two_of]
    norm_num [Complex.add_re, Complex.div_re, Complex.normSq_apply]
  have hRead : ∀ x : ℝ, x ≠ 0 → ∀ a b : ℝ,
      reading (oneRow.conjTranspose * oneRow) x a b =
        reading (twoRows.conjTranspose * twoRows) x a b := by
    intro x _ a b
    rw [oneRow_gram, twoRows_gram]
    norm_num [reading, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hSmall : (oneRow.conjTranspose * oneRow).rank ≤ 1 :=
    (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_width oneRow)
  have hFull : (twoRows.conjTranspose * twoRows).rank = 2 := by
    have hdet : (twoRows.conjTranspose * twoRows).det ≠ 0 := by
      rw [twoRows_gram, Matrix.det_fin_two_of]
      have h : (1 / 16 : ℂ) ≠ 0 := div_ne_zero one_ne_zero (by norm_num)
      simpa using mul_ne_zero h h
    simpa using Matrix.rank_of_det_ne_zero hdet
  rw [recover _ _ hOne hTwo hRead, hFull] at hSmall
  exact (by decide : ¬ (2 ≤ 1)) hSmall

end D5.S3.Quantum.Matrix.Schur.RealPortProbeObstruction
