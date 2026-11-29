/- GID: D5/S3/Quantum/Matrix/Schur/ThreePortMagnitudeObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Schur/ThreePortMagnitudeObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Matrix/Schur/ThreePortMagnitudeObstruction.claim; result=D5/S3/Quantum/Matrix/Schur/ThreePortMagnitudeObstruction.result; claim=D5/S3/Quantum/Matrix/Schur/ThreePortMagnitudeObstruction.claim
   digest: Three-port responses at a common pole can share magnitudes and have different ranks. -/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Entrywise magnitude measurements of a real matrix-valued response at one known pole. -/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace D5.S3.Quantum.Matrix.Schur.ThreePortMagnitudeObstruction

private def positiveResidue : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 1, 1; 1, 2, 1; 1, 1, 2]

private def negativeResidue : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -1, -1; -1, 2, -1; -1, -1, 2]

private def positiveCoupling : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4 / 3, 1 / 3, 1 / 3; 1 / 3, 4 / 3, 1 / 3; 1 / 3, 1 / 3, 4 / 3]

private def negativeCoupling : Matrix (Fin 2) (Fin 3) ℝ :=
  let r := Real.sqrt 2 / 2
  let s := Real.sqrt 6 / 2
  !![s, -s, 0; r, r, -2 * r]

private theorem positive_gram :
    positiveCouplingᵀ * positiveCoupling = positiveResidue := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [positiveCoupling, positiveResidue, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem negative_gram :
    negativeCouplingᵀ * negativeCoupling = negativeResidue := by
  have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [negativeCoupling, negativeResidue, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [hr, hs]

private theorem positive_rank : positiveResidue.rank = 3 := by
  have h : positiveResidue.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [positiveResidue]
  simpa using Matrix.rank_of_det_ne_zero h

private theorem negative_rank : negativeResidue.rank = 2 := by
  let takeTwo : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have h : (negativeResidue.submatrix takeTwo takeTwo).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change (2 : ℝ) * 2 - (-1) * (-1) ≠ 0
    norm_num
  apply le_antisymm
  · rw [← negative_gram, Matrix.rank_transpose_mul_self]
    exact Matrix.rank_le_height _
  · simpa only [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] using
      Matrix.rank_submatrix_le negativeResidue takeTwo takeTwo

/-- At positive residue scale and any nonzero real frequency, two explicit one-pole Gram
responses have equal entrywise magnitudes and ranks three and two. The quadratic reading of
the normalized sum of the first two ports differs by twice the scale divided by the frequency. -/
private theorem three_port_magnitude_obstruction :
    ∃ (B₊ : Matrix (Fin 3) (Fin 3) ℝ) (B₋ : Matrix (Fin 2) (Fin 3) ℝ),
      ∀ (c x : ℝ), 0 < c → x ≠ 0 →
        let S₊ := (c / x) • (B₊ᵀ * B₊)
        let S₋ := (c / x) • (B₋ᵀ * B₋)
        (∀ i j, |S₊ i j| = |S₋ i j|) ∧
          S₊.rank = 3 ∧ S₋.rank = 2 ∧
          ((S₊ 0 0 + S₊ 0 1 + S₊ 1 0 + S₊ 1 1) -
            (S₋ 0 0 + S₋ 0 1 + S₋ 1 0 + S₋ 1 1)) / 2 = 2 * (c / x) := by
  refine ⟨positiveCoupling, negativeCoupling, ?_⟩
  intro c x hc hx
  dsimp only
  rw [positive_gram, negative_gram]
  have hscale := mem_nonZeroDivisors_of_ne_zero (div_ne_zero (ne_of_gt hc) hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
    fin_cases i <;> fin_cases j <;> norm_num [positiveResidue, negativeResidue]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hscale, positive_rank]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hscale, negative_rank]
  · simp [positiveResidue, negativeResidue, Matrix.smul_apply]
    <;> ring


/-- Proposed rank recovery using every real-frequency entry magnitude at a known pole. -/
def claim : Prop :=
  ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin 3) ℝ) (C : Matrix (Fin n) (Fin 3) ℝ),
    (∀ (x : ℝ), x ≠ 0 → ∀ i j,
      |((1 / x) • (Bᵀ * B)) i j| = |((1 / x) • (Cᵀ * C)) i j|) →
    (Bᵀ * B).rank = (Cᵀ * C).rank

/-- Even all magnitudes fail to distinguish the ranks of two one-pole Gram responses. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨B, C, hdata⟩ := three_port_magnitude_obstruction
  have heq := h B C (fun x hx => (hdata 1 x (by norm_num) hx).1)
  obtain ⟨_, hB, hC, _⟩ := hdata 1 1 (by norm_num) (by norm_num)
  have hB' : (Bᵀ * B).rank = 3 := by simpa using hB
  have hC' : (Cᵀ * C).rank = 2 := by simpa using hC
  rw [hB', hC'] at heq
  exact (by decide : (3 : ℕ) ≠ 2) heq

end D5.S3.Quantum.Matrix.Schur.ThreePortMagnitudeObstruction
