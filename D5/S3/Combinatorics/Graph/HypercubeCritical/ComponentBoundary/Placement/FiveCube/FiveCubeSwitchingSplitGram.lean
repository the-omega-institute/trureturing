/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeSwitchingSplitGram
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.PosDef]
   utility: none
   digest: Switching a retained block preserves the split Gram identity. -/

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace FiveCubeGramCompression

open scoped Matrix

variable {L H R : Type*} [Fintype L] [Fintype H] [Fintype R] [DecidableEq R]

/-- Switching the retained block preserves the split Gram identity when the missing
block is multiplied by the same column signs. -/
theorem switched_split_gram [DecidableEq L] (a : L → ℝ) (d : R → ℝ)
    (Bₛ Bₒ : Matrix L R ℝ) (Cₛ : Matrix H R ℝ) {μ : ℝ}
    (ha : ∀ i, a i * a i = 1) (hd : ∀ j, d j * d j = 1)
    (hswitch : Bₛ = Matrix.diagonal a * Bₒ * Matrix.diagonal d)
    (hgram : Bₛᵀ * Bₛ + Cₛᵀ * Cₛ = μ • (1 : Matrix R R ℝ)) :
    Bₒᵀ * Bₒ + (Cₛ * Matrix.diagonal d)ᵀ * (Cₛ * Matrix.diagonal d) =
      μ • (1 : Matrix R R ℝ) := by
  let A := Matrix.diagonal a
  let D := Matrix.diagonal d
  change Bₛ = A * Bₒ * D at hswitch
  have hAA : Aᵀ * A = 1 := by
    simp only [A, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ha, Matrix.diagonal_one]
  have hDD : D * D = 1 := by
    simp only [D, Matrix.diagonal_mul_diagonal, hd, Matrix.diagonal_one]
  have hDt : Dᵀ = D := Matrix.diagonal_transpose d
  have hBD : Bₛ * D = A * Bₒ := by
    rw [hswitch, Matrix.mul_assoc (A * Bₒ) D D, hDD, Matrix.mul_one]
  have hretained : (Bₛ * D)ᵀ * (Bₛ * D) = Bₒᵀ * Bₒ := by
    calc
      (Bₛ * D)ᵀ * (Bₛ * D) = Bₒᵀ * (Aᵀ * A) * Bₒ := by
        rw [hBD, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAA, Matrix.mul_one]
  calc
    Bₒᵀ * Bₒ + (Cₛ * D)ᵀ * (Cₛ * D) = Dᵀ * (Bₛᵀ * Bₛ + Cₛᵀ * Cₛ) * D := by
      rw [← hretained]
      simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = μ • (1 : Matrix R R ℝ) := by
      rw [hgram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hDt, hDD]

/-- The missing block's Gram is the positive semidefinite remainder of the budget. -/
theorem posSemidef_sub_gram (B : Matrix L R ℝ) (C : Matrix H R ℝ) {μ : ℝ}
    (hgram : Bᵀ * B + Cᵀ * C = μ • (1 : Matrix R R ℝ)) :
    (μ • (1 : Matrix R R ℝ) - Bᵀ * B).PosSemidef := by
  rw [← hgram, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self C

end FiveCubeGramCompression
