/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseNonnegativeQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseNonnegativeQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover the permanent of an arbitrary rational matrix from k+1 nonnegative external literal-weight evaluations on a single two-clause board file pair, with explicit signed integer coefficients. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseRookCurve
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceReduction
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClausePermanent
import D5.S3.Geometry.AngularReadouts.InterpolationBinaryWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseNonnegativeQueries
open Complexity Finset ThreeLiteralRookClauses
open DiagonalSlotRooks (boardEdges)
open KleinOctantSATTwoClauseRookCurve (curve leaf)
open KleinOctantSATFirstTrueTwoClausePermanent (board)
open KleinOctantSATFirstTrueTwoClauseGraph (vertex)
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATFirstTruePairReadout (Weights interpret)
open SignedPermanentInterpolation (node)
set_option autoImplicit false
variable {k : ℕ}

noncomputable def weights (A : Matrix (Fin k) (Fin k) ℚ) (t : ℚ) : Weights := fun i b =>
  if h : i<Area k+k then if b then (leaf A ⟨i,h⟩).eval t else 1 else 1

theorem nonnegative (A : Matrix (Fin k) (Fin k) ℚ) (j : Fin (k+1)) (i : ℕ) (b : Bool) :
    0≤weights A (node j) i b := by
  unfold weights
  split_ifs
  · exact KleinOctantSATTwoClauseRookCurve.leaf_nonneg A (Nat.cast_nonneg _) _
  all_goals norm_num

theorem sample (A : Matrix (Fin k) (Fin k) ℚ) (t : ℚ) :
    interpret (weights A t) (KleinOctantSATFirstTrueSourceReduction.target (SAT.encode (board k)))=
      some ((curve A).eval t) := by
  rw [KleinOctantSATFirstTrueSourceReduction.weighted,KleinOctantSATTwoClauseRookCurve.evaluate]
  apply congrArg some
  have table := KleinOctantSATFirstTrueTwoClauseGraph.weighted (boardEdges k) (fun i => (leaf A i).eval t)
  have atVar (p : Label (board k)) : weights A t p.1.val p.2 =
      if p.2 then (leaf A ((vertex (boardEdges k)).symm p.1)).eval t else 1 := by
    obtain ⟨i,hi⟩ := (vertex (boardEdges k)).surjective p.1
    rw [←hi,Equiv.symm_apply_apply]
    change weights A t i.val p.2=_
    simp [weights,i.isLt]
  simp only [atVar]
  exact table

/-- All samples use the same face and directory bytes. Only the external weights vary. -/
theorem file_queries (A : Matrix (Fin k) (Fin k) ℚ) :
    ∃ y : Fin (k+1) → ℚ,
      (∀ j, interpret (weights A (node j)) (KleinOctantSATFirstTrueSourceReduction.target (SAT.encode (board k)))=some (y j)) ∧
      (∀ (j : Fin (k+1)) i b, 0≤weights A (node j) i b) ∧
      A.permanent=∑ j, (InterpolationBinaryWeights.weight j : ℚ)*y j := by
  refine ⟨fun j => (curve A).eval (node j),fun j => sample A (node j),nonnegative A,?_⟩
  simpa only [KleinOctantSATTwoClauseRookCurve.at_signed,InterpolationBinaryWeights.coefficient_eq] using
    SignedPermanentInterpolation.at_neg_one (curve A) (KleinOctantSATTwoClauseRookCurve.degree A)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseNonnegativeQueries
