/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeGramCompression
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Eigenspace.Basic]
   utility: none
   digest: Missing rows bound the nullity and force a large eigenvalue-five space. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The retained and missing row blocks of a matrix on the same selected columns.
For complementary row sets `L` and `H`, restricting `Aᵀ * A = μ • 1` to `R × R`
gives the split Gram identity for `B = A[L,R]` and `C = A[H,R]`. -/

namespace FiveCubeGramCompression

open scoped Matrix

variable {L H R : Type*} [Fintype L] [Fintype H] [Fintype R]

/-- The nullity of the missing row block is at least the number of selected columns
minus the number of missing rows. -/
theorem card_sub_le_finrank_ker (C : Matrix H R ℝ) :
    Fintype.card R - Fintype.card H ≤ Module.finrank ℝ (LinearMap.ker C.mulVecLin) := by
  have hrankNullity := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hrankNullity
  have hrange : Module.finrank ℝ (LinearMap.range C.mulVecLin) ≤ Fintype.card H := by
    simpa only [Module.finrank_pi] using (LinearMap.range C.mulVecLin).finrank_le
  omega

variable [DecidableEq R]

/-- The submodule inclusion is the linear injection induced by the identity on
the selected column coordinates. -/
theorem ker_le_gram_eigenspace (B : Matrix L R ℝ) (C : Matrix H R ℝ) {μ : ℝ}
    (hgram : Bᵀ * B + Cᵀ * C = μ • (1 : Matrix R R ℝ)) :
    LinearMap.ker C.mulVecLin ≤ Module.End.eigenspace (Bᵀ * B).mulVecLin μ := by
  intro x hx
  have hxC : C *ᵥ x = 0 := by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
  apply Module.End.mem_eigenspace_iff.mpr
  change (Bᵀ * B) *ᵥ x = μ • x
  calc
    (Bᵀ * B) *ᵥ x = (Bᵀ * B + Cᵀ * C) *ᵥ x := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec x Cᵀ C, hxC, Matrix.mulVec_zero, add_zero]
    _ = μ • x := by rw [hgram, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Each contributing component accounts for at most one dimension and at least
ten vertices. The resulting dimension bound gives the five-cube capacity. -/
theorem card_add_le_seventeen (B : Matrix L R ℝ) (C : Matrix H R ℝ)
    (hgram : Bᵀ * B + Cᵀ * C = (5 : ℝ) • (1 : Matrix R R ℝ))
    (hrows : Fintype.card L + Fintype.card H = 16)
    (hcomponents : 10 * Module.finrank ℝ (Module.End.eigenspace (Bᵀ * B).mulVecLin 5) ≤
      Fintype.card L + Fintype.card R) :
    Fintype.card L + Fintype.card R ≤ 17 := by
  have hdim : Fintype.card R - Fintype.card H ≤
      Module.finrank ℝ (Module.End.eigenspace (Bᵀ * B).mulVecLin 5) :=
    (card_sub_le_finrank_ker C).trans (Submodule.finrank_mono (ker_le_gram_eigenspace B C hgram))
  omega

end FiveCubeGramCompression
