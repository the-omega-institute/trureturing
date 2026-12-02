/- GID: D5/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/FullSpark/BinaryLaplacianCofactor
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: none
   digest: Zero-sum rank deletion and the attained binary Laplacian cofactor formula. -/

module

public import D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! Deleting a row and a column preserves the rank of a matrix whose row and
column sums vanish. For the binary Laplacian, the determinant of the resulting
principal submatrix decides the corank-one branch of the full-spark rank formula. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Matrix

private theorem rank_delete_zero_sum_column {K R C : Type*} [Field K]
    [Fintype C] [DecidableEq C] (A : Matrix R C K) (c : C)
    (h : ∀ i, ∑ j, A i j = 0) :
    (A.submatrix id (Subtype.val : {j : C // j ≠ c} → C)).rank = A.rank := by
  let B := A.submatrix id (Subtype.val : {j : C // j ≠ c} → C)
  let E : Matrix {j : C // j ≠ c} C K :=
    Matrix.of fun j k => if k = c then -1 else if j.val = k then 1 else 0
  have h_restore : B * E = A := by
    ext i k
    change (∑ j : {j : C // j ≠ c}, A i j.val *
      (if k = c then -1 else if j.val = k then 1 else 0)) = A i k
    by_cases hk : k = c
    · subst k
      simp only [ite_true, mul_neg, mul_one, Finset.sum_neg_distrib]
      apply neg_eq_of_add_eq_zero_right
      rw [← Finset.sum_subtype (Finset.univ.erase c) (fun j => by simp) (A i)]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ c)).trans (h i)
    · let k' : {j : C // j ≠ c} := ⟨k, hk⟩
      simp only [ite_eq_right hk]
      rw [Fintype.sum_eq_single k']
      · simp [k']
      · intro j hj
        have hjk : j.val ≠ k := fun he => hj (Subtype.ext he)
        simp [hjk]
  refine le_antisymm (rank_submatrix_le A _ _) ?_
  calc
    A.rank = (B * E).rank := congrArg rank h_restore.symm
    _ ≤ B.rank := rank_mul_le_left _ _

/-- Deleting any chosen row and column preserves rank when every row and
column sums to zero. The row and column types can have different sizes. -/
theorem rank_delete_row_column_of_sum_eq_zero {K R C : Type*} [Field K]
    [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C K) (r : R) (c : C)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0) :
    (A.submatrix (Subtype.val : {i : R // i ≠ r} → R)
      (Subtype.val : {j : C // j ≠ c} → C)).rank = A.rank := by
  classical
  let B := A.submatrix id (Subtype.val : {j : C // j ≠ c} → C)
  have h_delete := rank_delete_zero_sum_column Bᵀ r (fun j => hcol j.val)
  have h_row :
      (B.submatrix (Subtype.val : {i : R // i ≠ r} → R) id).rank = B.rank := by
    simpa only [← transpose_submatrix, rank_transpose] using h_delete
  exact h_row.trans (rank_delete_zero_sum_column A c hrow)

end Matrix

namespace D5.FullSpark

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At any vertex, the binary Laplacian's principal cofactor is nonzero
exactly when the Laplacian has corank one. -/
theorem binary_laplacian_cofactor_ne_zero_iff (v : V) :
    ((G.lapMatrix (ZMod 2)).submatrix
      (Subtype.val : {i : V // i ≠ v} → V) Subtype.val).det ≠ 0 ↔
    (G.lapMatrix (ZMod 2)).rank = Fintype.card V - 1 := by
  have hrow (i : V) : ∑ j, G.lapMatrix (ZMod 2) i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (G.lapMatrix_mulVec_one_eq_zero (ZMod 2)) i
  have hcol (j : V) : ∑ i, G.lapMatrix (ZMod 2) i j = 0 := by
    simpa only [(G.isSymm_lapMatrix (ZMod 2)).apply j] using hrow j
  have hcard : Fintype.card {i : V // i ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = v)]
    simp
  let B : Matrix {i : V // i ≠ v} {i : V // i ≠ v} (ZMod 2) :=
    (G.lapMatrix (ZMod 2)).submatrix
    (Subtype.val : {i : V // i ≠ v} → V) Subtype.val
  change B.det ≠ 0 ↔ _
  rw [← Matrix.rank_delete_row_column_of_sum_eq_zero _ v v hrow hcol, ← hcard]
  exact isUnit_iff_ne_zero.symm.trans
    ((Matrix.isUnit_iff_isUnit_det B).symm.trans
      (Matrix.mulVec_surjective_iff_isUnit.symm.trans
        Matrix.mulVec_surjective_iff_rank_eq_card))

open scoped Classical in
/-- One principal cofactor determines the nontrivial branch of the binary
full-spark minimum rank, and the resulting rank is feasible and least. -/
theorem binary_minimum_rank_cofactor (v : V) :
    let rank := if G = ⊥ then 0 else if G = ⊤ then 1 else
      if ((G.lapMatrix (ZMod 2)).submatrix
        (Subtype.val : {i : V // i ≠ v} → V) Subtype.val).det = 1 then
        Fintype.card V - 1 else Fintype.card V
    minimumRank G (ZMod 2) = rank ∧ IsLeast (feasibleRanks G (ZMod 2)) rank := by
  classical
  have h_binary (x : ZMod 2) : x = 1 ↔ x ≠ 0 := by
    refine ⟨fun hx => hx ▸ one_ne_zero, fun hx => ?_⟩
    fin_cases x
    · exact (hx rfl).elim
    · rfl
  dsimp only
  simpa only [binaryMinimumRankFormula, h_binary, binary_laplacian_cofactor_ne_zero_iff G v]
    using binary_minimum_rank_eq G

end D5.FullSpark
