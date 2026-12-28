/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/RealGeneratingSubcover
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/RealGeneratingSubcover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A generating subcover preserves the entire grouped real threshold set. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.RealAxisScores IntervalGroupedScore

set_option autoImplicit false

/-- The real threshold set is preserved by a subcover that generates the original cover. -/
theorem real_scores_generating_subcover {k m n : ℕ}
    (M N : Finset (Finset (Fin k))) (r : ℕ)
    (rowsM : Fin (m + 1) → ↥M) (rowsN : Fin (n + 1) → ↥N)
    (completeM : Function.Surjective rowsM) (completeN : Function.Surjective rowsN)
    (subset : N ⊆ M) (generates : ∀ S ∈ M, ∃ T ∈ N, T ⊆ S) :
    realScores M r rowsM = realScores N r rowsN := by
  ext s
  rw [real_score_iff_axis_labels M r rowsM completeM s,
    real_score_iff_axis_labels N r rowsN completeN s]
  constructor
  · rintro ⟨x, bounds, scores⟩
    exact ⟨x, bounds, fun T member => scores T (subset member)⟩
  · rintro ⟨x, bounds, scores⟩
    refine ⟨x, bounds, fun S member => ?_⟩
    obtain ⟨T, retained, inclusion⟩ := generates S member
    have comparison : signedAxisScore T x ≤ signedAxisScore S x := by
      unfold signedAxisScore
      apply sum_le_sum
      intro i _
      by_cases inT : i ∈ T
      · simp [inT, inclusion inT]
      · by_cases inS : i ∈ S
        · have nonnegative : 0 ≤ x i := (Nat.cast_nonneg (r % 2)).trans (bounds i).1
          simp [inT, inS, nonnegative]
        · simp [inT, inS]
    exact (scores T retained).trans comparison

end D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover
