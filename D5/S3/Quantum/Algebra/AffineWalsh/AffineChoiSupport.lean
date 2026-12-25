/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AffineChoiSupport
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AffineChoiSupport
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: Normalized Kraus families in the affine matrix image correspond to positive Choi matrices with identity output marginal and range in the vectorized image. -/

import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open scoped ComplexOrder

private def vectorize : Matrix Cell Cell ℂ →ₗ[ℂ] (Cell × Cell → ℂ) where
  toFun K p := K p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem vectorize_injective : Function.Injective vectorize := by
  intro A B h
  funext i j
  exact congrFun h (i,j)

/-- Vectorized represented affine operators in the output-first Choi convention. -/
noncomputable def affineChoiSpace : Submodule ℂ (Cell × Cell → ℂ) :=
  (LinearMap.range (affineCoefficients ℂ)).map vectorize

/-- Trace over the output coordinate of an output-first Choi matrix. -/
def outputMarginal (C : Matrix (Cell × Cell) (Cell × Cell) ℂ) : Matrix Cell Cell ℂ :=
  fun i j => ∑ o, C (o,i) (o,j)

private def krausColumns {J : Type*} (K : J → Matrix Cell Cell ℂ) :
    Matrix (Cell × Cell) J ℂ := fun p k => K k p.1 p.2

private theorem choi_gram {J : Type*} [Fintype J] (K : J → Matrix Cell Cell ℂ) :
    (MatrixMap.of_kraus K K).choi_matrix = krausColumns K * (krausColumns K)ᴴ := by
  rw [MatrixMap.choi_of_kraus]
  ext p q
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rfl

private theorem gram_range {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) : (B * Bᴴ).mulVecLin.range = B.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    exact ⟨Bᴴ *ᵥ v, mulVec_mulVec v B Bᴴ⟩
  · change B.rank ≤ (B * Bᴴ).rank
    calc
      B.rank = Bᴴ.rank := (rank_conjTranspose B).symm
      _ = (B * Bᴴ).rank := by simpa only [conjTranspose_conjTranspose] using
        (rank_conjTranspose_mul_self Bᴴ).symm
      _ ≤ (B * Bᴴ).rank := le_rfl

private theorem normalized_marginal {J : Type*} [Fintype J] (K : J → Matrix Cell Cell ℂ) :
    outputMarginal (MatrixMap.of_kraus K K).choi_matrix = (∑ k, (K k)ᴴ * K k)ᵀ := by
  rw [MatrixMap.choi_of_kraus]
  funext i j
  simp only [outputMarginal, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro o _
  exact mul_comm _ _

set_option maxRecDepth 1024 in
/-- The Choi characterization of channels in the actual represented affine space.
A Kraus family indexed by `Cell × Cell` suffices for its positive Choi matrix. -/
theorem affine_kraus_iff_choi (N : MatrixMap Cell Cell ℂ) :
    (∃ K : (Cell × Cell) → Matrix Cell Cell ℂ, N = MatrixMap.of_kraus K K ∧
      (∀ k, K k ∈ LinearMap.range (affineCoefficients ℂ)) ∧ (∑ k, (K k)ᴴ * K k) = 1) ↔
      N.choi_matrix.PosSemidef ∧ outputMarginal N.choi_matrix = 1 ∧
        N.choi_matrix.mulVecLin.range ≤ affineChoiSpace := by
  classical
  constructor
  · rintro ⟨K, rfl, supported, normalized⟩
    refine ⟨(MatrixMap.choi_PSD_iff_CP_map _).mp
      (MatrixMap.of_kraus_isCompletelyPositive K), ?_, ?_⟩
    · rw [normalized_marginal, normalized, Matrix.transpose_one]
    · rw [choi_gram, gram_range (krausColumns K), Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.mem_map.mpr ⟨K j, supported j, rfl⟩
  · rintro ⟨positive, normalized, supported⟩
    obtain ⟨K, h⟩ := MatrixMap.exists_kraus_of_choi_PSD _ positive
    obtain rfl := MatrixMap.choi_matrix_inj h
    refine ⟨K, rfl, ?_, ?_⟩
    · intro j
      rw [choi_gram, gram_range (krausColumns K)] at supported
      have mem : vectorize (K j) ∈ affineChoiSpace := by
        apply supported
        refine ⟨Pi.single j 1, ?_⟩
        change (krausColumns K) *ᵥ Pi.single j 1 = (krausColumns K).col j
        exact Matrix.mulVec_single_one (krausColumns K) j
      obtain ⟨X, hX, he⟩ := Submodule.mem_map.mp mem
      exact (vectorize_injective he) ▸ hX
    · rw [normalized_marginal] at normalized
      simpa only [Matrix.transpose_transpose, Matrix.transpose_one] using
        congrArg Matrix.transpose normalized

end D5.S3.Quantum.Algebra.AffineWalsh
