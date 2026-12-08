/- GID: D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix
   mirror-E: none(waiver:finite-certificate-support-for-an-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: none
   digest: Embedded branch minors bound seed rank and block diagonal rank adds across the copies. -/

import D5.S3.Combinatorics.Graph.Forts.MojallalBaseRank
import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61Apex
import D5.S3.Combinatorics.SpectralGraph.UnequalSpiderPowerZeroForcing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61

noncomputable section

open D5.S3.Combinatorics.SpectralGraph.UnequalSpiderPowerZeroForcing
  (SymGraphMatrices matrixNullity maxSymNullity)
open scoped BigOperators Matrix

/-! ## The rank bound on D -/

/-- Both copies map `none` to the shared root, with `some x` in branch `i`. -/
private def branchEmbedding (i : Fin 2) : MojallalRank.BranchVertex ↪ V17 where
  toFun x := x.elim root (branchVertex i)
  inj' := by
    change ∀ x y : MojallalRank.BranchVertex,
      x.elim root (branchVertex i) = y.elim root (branchVertex i) → x = y
    revert i
    decide +kernel

private instance (x y : MojallalRank.BranchVertex) : Decidable (MojallalRank.BranchAdj x y) :=
  inferInstanceAs (Decidable ((x, y) ∈ MojallalRank.branchEdges ∨
    (y, x) ∈ MojallalRank.branchEdges))

private theorem branchEmbedding_adj :
    ∀ (i : Fin 2) (x y : MojallalRank.BranchVertex),
      D.Adj (branchEmbedding i x) (branchEmbedding i y) ↔ MojallalRank.BranchAdj x y := by
  decide +kernel

private theorem branchEmbedding_cross :
    ∀ x y : Fin 8,
      branchEmbedding 1 (some x) ≠ branchEmbedding 0 (some y) ∧
        ¬ D.Adj (branchEmbedding 1 (some x)) (branchEmbedding 0 (some y)) := by
  decide +kernel

/-- Every allowed real symmetric realization of D has rank at least fourteen. -/
theorem d_rank_lower (A : Matrix V17 V17 ℝ) (hA : A ∈ SymGraphMatrices D) :
    14 ≤ A.rank :=
  MojallalRank.rank_D_ge_fourteen D (branchEmbedding 0) (branchEmbedding 1)
    (branchEmbedding_adj 0) (branchEmbedding_adj 1) branchEmbedding_cross A hA.1 hA.2

private theorem rank_add_nullity {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : A.rank + matrixNullity A = Fintype.card V := by
  simpa only [Matrix.rank, matrixNullity, Module.finrank_pi] using
    A.mulVecLin.finrank_range_add_finrank_ker

private theorem block_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix V17 V17 ℝ) (x : (Σ _ : ι, V17) → ℝ) (i : ι) (v : V17) :
    (Matrix.blockDiagonal' B).mulVec x ⟨i, v⟩ =
      (B i).mulVec (fun w => x ⟨i, w⟩) v := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro w _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
  · simp

private def blockKernelEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix V17 V17 ℝ) :
    LinearMap.ker (Matrix.blockDiagonal' B).mulVecLin ≃ₗ[ℝ]
      ∀ i, LinearMap.ker (B i).mulVecLin where
  toFun x i := ⟨fun w => x.val ⟨i, w⟩, by
    have hx := LinearMap.mem_ker.mp x.property
    apply LinearMap.mem_ker.mpr
    funext v
    simpa only [Matrix.mulVecLin_apply, block_mulVec, Pi.zero_apply]
      using congrFun hx ⟨i, v⟩⟩
  invFun y := ⟨fun q => (y q.1).val q.2, by
    apply LinearMap.mem_ker.mpr
    funext ⟨i, v⟩
    simpa only [Matrix.mulVecLin_apply, block_mulVec, Pi.zero_apply]
      using congrFun (LinearMap.mem_ker.mp (y i).property) v⟩
  left_inv x := Subtype.ext rfl
  right_inv y := funext fun i => Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rank adds over a finite family of disjoint D-sized blocks. -/
theorem block_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix V17 V17 ℝ) :
    (Matrix.blockDiagonal' B).rank = ∑ i, (B i).rank := by
  have hnull : matrixNullity (Matrix.blockDiagonal' B) =
      ∑ i, matrixNullity (B i) :=
    (blockKernelEquiv B).finrank_eq.trans (Module.finrank_pi_fintype ℝ)
  have htotal := rank_add_nullity (Matrix.blockDiagonal' B)
  rw [hnull, Fintype.card_sigma] at htotal
  have hsum :
      (∑ i, ((B i).rank + matrixNullity (B i))) =
        ∑ _ : ι, Fintype.card V17 :=
    Finset.sum_congr rfl (fun i _ => rank_add_nullity (B i))
  rw [Finset.sum_add_distrib] at hsum
  omega

end

end D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61
