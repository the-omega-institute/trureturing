/- GID: D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/PairedDiagonalRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.SchurComplement]
   utility: none
   digest: A matrix of paired diagonal blocks has rank given by its nonzero pivots and two-by-two determinants. -/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fintype.Sum

namespace D5.S3.LinearAlgebra.PairedDiagonalRank

open Matrix

set_option autoImplicit false

/-- A family of two-dimensional blocks, with first and second coordinates
grouped into the two halves of the matrix. -/
def pairedMatrix {I K : Type*} [DecidableEq I] [Zero K]
    (a b c d : I → K) : Matrix (I ⊕ I) (I ⊕ I) K :=
  fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)

/-- Each nonzero first pivot contributes one to rank; precisely those pairs
with nonzero two-by-two determinant contribute a second dimension. -/
theorem rank_pairedMatrix {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (a b c d : I → K) (ha : ∀ i, a i ≠ 0) :
    (pairedMatrix a b c d).rank =
      Fintype.card I + (Finset.univ.filter fun i => a i * d i ≠ b i * c i).card := by
  classical
  let A := diagonal a
  let B := diagonal b
  let C := diagonal c
  let D := diagonal d
  have hA : diagonal (fun i => (a i)⁻¹) * A = 1 := by
    dsimp [A]
    rw [diagonal_mul_diagonal]
    simp [ha]
  let : Invertible A := invertibleOfLeftInverse _ _ hA
  have hAi : ⅟A = diagonal (fun i => (a i)⁻¹) := invOf_eq_left_inv hA
  let L : Matrix (I ⊕ I) (I ⊕ I) K := fromBlocks (1 : Matrix I I K) 0 (C * ⅟A) 1
  let U : Matrix (I ⊕ I) (I ⊕ I) K := fromBlocks (1 : Matrix I I K) (⅟A * B) 0 1
  let : Invertible (1 : Matrix I I K) := invertibleOne
  let : Invertible L := fromBlocksZero₁₂Invertible _ _ _
  let : Invertible U := fromBlocksZero₂₁Invertible _ _ _
  change (fromBlocks A B C D).rank = _
  rw [fromBlocks_eq_of_invertible₁₁ A B C D]
  change (L * fromBlocks A 0 0 (D - C * ⅟A * B) * U).rank = _
  rw [rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_invertible U),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_invertible L)]
  rw [hAi]
  dsimp [A, B, C, D]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub, fromBlocks_diagonal,
    rank_diagonal]
  rw [Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum]
  change Fintype.card {i // a i ≠ 0} +
    Fintype.card {i // d i - c i * (a i)⁻¹ * b i ≠ 0} = _

  have hcard : Fintype.card {i // a i ≠ 0} = Fintype.card I := by
    rw [Fintype.card_subtype]
    simp [ha]
  rw [hcard, Fintype.card_subtype]
  apply congrArg (fun k : ℕ => Fintype.card I + k)
  apply congrArg (fun s : Finset I => s.card)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h : a i ≠ 0 := ha i
  have hcalc : d i - c i * (a i)⁻¹ * b i = 0 ↔ a i * d i = b i * c i := by
    rw [sub_eq_zero]
    constructor
    · intro he
      rw [he]
      field_simp [h]
    · intro he
      apply mul_left_cancel₀ h
      rw [he]
      field_simp [h]
  exact not_congr hcalc
end D5.S3.LinearAlgebra.PairedDiagonalRank
