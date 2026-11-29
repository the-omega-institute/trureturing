/-
  D5/S3/Analytic/GoldenTomography/DeterminantPronyCollision.lean
  digest: A two-port determinant cancels the middle pole of a positive
    residue response while the exterior trace detects it.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.GoldenTomography.DeterminantPronyCollision

/-- Splitting the second port's mass between the outer poles creates a zero
at the first port's middle pole. The resulting three-pole response and the
two-pole response have equal determinants and a strictly negative trace gap
at every exterior frequency. The split residues are positive and sum to the
original mass. -/
theorem determinant_prony_collision {a b c m z : ℝ}
    (hab : a < b) (hbc : b < c) (hm : 0 < m) (hz : c < z) :
    let left := m * (b - a) / (c - a)
    let right := m * (c - b) / (c - a)
    let split := left / (z - a) + right / (z - c)
    let three := Matrix.diagonal ![m / (z - b), split]
    let two := Matrix.diagonal ![m / (z - a), m / (z - c)]
    0 < left ∧ 0 < right ∧ left + right = m ∧
      three.det = two.det ∧
      three.trace - two.trace = -(m * (b - a) * (c - b)) / ((z - a) * (z - b) * (z - c)) ∧
      three.trace < two.trace := by
  dsimp only
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have hza : 0 < z - a := sub_pos.mpr (hab.trans (hbc.trans hz))
  have hzb : 0 < z - b := sub_pos.mpr (hbc.trans hz)
  have hzc : 0 < z - c := sub_pos.mpr hz
  let left := m * (b - a) / (c - a)
  let right := m * (c - b) / (c - a)
  let split := left / (z - a) + right / (z - c)
  have hmass : left + right = m := by
    dsimp [left, right]
    field_simp [hca.ne'] <;> ring
  have hsplit : split = m * (z - b) / ((z - a) * (z - c)) := by
    dsimp [split, left, right]
    field_simp [hca.ne', hza.ne', hzc.ne'] <;> ring
  have hdet : (m / (z - b)) * split = (m / (z - a)) * (m / (z - c)) := by
    rw [hsplit]
    field_simp [hza.ne', hzb.ne', hzc.ne'] <;> ring
  have hgap : m / (z - b) + split - (m / (z - a) + m / (z - c)) =
      -(m * (b - a) * (c - b)) / ((z - a) * (z - b) * (z - c)) := by
    rw [hsplit]
    field_simp [hza.ne', hzb.ne', hzc.ne'] <;> ring
  have htrace : m / (z - b) + split < m / (z - a) + m / (z - c) := by
    apply sub_neg.mp
    rw [hgap]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hm hba) hcb))
      (mul_pos (mul_pos hza hzb) hzc)
  refine ⟨div_pos (mul_pos hm hba) hca, div_pos (mul_pos hm hcb) hca, hmass, ?_, ?_, ?_⟩
  · simpa only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hdet
  · simpa only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hgap
  · simpa only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using htrace

end D5.S3.Analytic.GoldenTomography.DeterminantPronyCollision
