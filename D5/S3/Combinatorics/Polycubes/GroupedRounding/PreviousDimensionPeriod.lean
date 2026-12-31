/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One fewer free coordinate bounds the common radius step at the explicit onset. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

/-! A dimension bound for the eventual radius step, valid from the explicit uniform onset. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.PreviousDimensionPeriod

open Finset CooperativeFillTime ConvexFillRate
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FiniteOddRadiusOnset UniformOddRadiusPeriod OddPeriodVertexBound
open D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators (divisor_lcm_pos)

private theorem grouped_eventual_smaller_period {k m : ℕ} (positive : 0 < k)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2 * (n + halfPeriod (k - 1)) + 1) = floorGap M rows (2 * n + 1) := by
  obtain ⟨s, u, _, box, lower, upper⟩ :=
    OddPeriodScoreWitness.homogeneous_shift_witness positive M ⟨_, (rows 0).property⟩
  exact OddPeriodScoreWitness.floor_gap_eventual_period_of_shift M rows complete
    (halfPeriod (k - 1)) (divisor_lcm_pos _) s u box lower upper


private theorem grouped_smaller_period_at_onset {k m : ℕ} (positive : 0 < k)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∀ n ≥ halfPeriod k * smallBound k,
      floorGap M rows (2 * (n + halfPeriod (k - 1)) + 1) = floorGap M rows (2 * n + 1) := by
  exact ScoreGapPeriodicity.period_at_fixed_onset (fun n => floorGap M rows (2 * n + 1))
    (divisor_lcm_pos _) (explicit_common_odd_onset k M m rows complete)
    (grouped_eventual_smaller_period positive M rows complete)

/-- The shorter radius step works from the existing explicit uniform starting index. -/
theorem physical_period_at_explicit_onset {d k m : ℕ} (positive : 0 < k)
    (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (reachable : (feasibleVectors L R D).Nonempty) (enough : k ≤ D)
    (cover : ExactCover L R D e M) (complete : Function.Surjective rows)
    (n : ℕ) (large : halfPeriod k * smallBound k ≤ n) (first next : ℕ)
    (firstLeast : IsLeast {t | AttainableBy L R (2*n+1+1) D t} first)
    (nextLeast : IsLeast {t | AttainableBy L R (2*(n+halfPeriod (k-1))+1+1) D t} next) :
    physicalGap D M rows (2*(n+halfPeriod (k-1))+1) next =
      physicalGap D M rows (2*n+1) first := by
  rw [Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ nextLeast,
    Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ firstLeast]
  exact grouped_smaller_period_at_onset positive M rows complete n large

end D5.S3.Combinatorics.Polycubes.GroupedRounding.PreviousDimensionPeriod
