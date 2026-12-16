/- GID: D5/S3/Combinatorics/SquareTilings/FiniteSquareBound
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop finite square bound for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquarePackings
import D5.S3.Combinatorics.SquareTilings.TargetReduction

/-! Develop finite square bound for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

open scoped BigOperators

theorem squarePackings_count_lower (d stages maxDiscarded : ℕ)
    (histories : Finset (List (Finset (SquareEdge d))))
    (hStages : ∀ h ∈ histories, h.length = stages)
    (hDiscarded : ∀ h ∈ histories, totalDiscarded (squareVertices d) Finset.univ h ≤ maxDiscarded)
    (pi : Fin stages → ℝ) (hPi : ∑ i, pi i = 1) (hPiPos : ∀ i, 0 ≤ pi i)
    {mass transcriptLog labelLog : ℝ}
    (hCount : mass ≤ (histories.card : ℝ) * Real.exp (-transcriptLog))
    (hLabel : ∀ h (hh : h ∈ histories),
      Real.exp (-labelLog) ≤ ∏ e, pi (labelsOnMatching (squareVertices d) Finset.univ h
        (retainedHistory (squareVertices d) Finset.univ h) stages rfl (hStages h hh) e)) :
    mass * Real.exp (transcriptLog - labelLog) ≤
      ((historyPackings d histories).ncard : ℝ) *
        ∑ j ∈ Finset.range (maxDiscarded + 1), ((stages * Fintype.card
          {B : Set (GKWPoint 2 d) // gkwCube B 2}).choose j : ℝ) := by
  have hNonempty (e : SquareEdge d) : (squareVertices d e).Nonempty :=
    Finset.card_pos.mp (by rw [squareVertices_size]; decide)
  have hPack := retainedHistory_count_lower (squareVertices d) hNonempty Finset.univ histories
    stages maxDiscarded hStages hDiscarded pi hPi hPiPos (Real.exp_nonneg (-labelLog)) hLabel
  rw [← historyPackings_card, possibleDiscarded_card, Nat.cast_sum] at hPack
  have hExp : Real.exp (-transcriptLog) * Real.exp (transcriptLog - labelLog) =
      Real.exp (-labelLog) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ ((histories.card : ℝ) * Real.exp (-transcriptLog)) * Real.exp (transcriptLog - labelLog) :=
      mul_le_mul_of_nonneg_right hCount (Real.exp_nonneg _)
    _ = (histories.card : ℝ) * Real.exp (-labelLog) := by rw [mul_assoc, hExp]
    _ ≤ _ := hPack

theorem squarePackings_fourLayer_bound (d holeBound : ℕ)
    (histories : Finset (List (Finset (SquareEdge d))))
    (hHoles : ∀ h ∈ histories,
      (finalAlive (squareVertices d) Finset.univ h).card +
        4 * totalDiscarded (squareVertices d) Finset.univ h ≤ holeBound) :
    (((historyPackings d histories).ncard : ℝ))^4 ≤
      ((gkwSmallHoleSets d holeBound).card : ℝ)^3 * gkwF 2 (d + 2) {2} :=
  gkw_combined_four_layer_bound (gkwSmallHoleSets d holeBound) (historyPackings d histories)
    (historyPackings_small_holes d histories holeBound hHoles)

end GKWSquareStage

end GKW
