/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisBinaryMinorPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisBinaryMinorPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact small-order binary determinant bound gives seven axes a radius step of 5040. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
import D5.S3.LinearAlgebra.Matrix.SmallOrderBinaryDeterminants

/-! A smaller sufficient period on seven reachable bilateral axes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisBinaryMinorPeriod

open Finset CooperativeFillTime ConvexFillRate
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FiniteOddRadiusOnset UniformOddRadiusPeriod OddPeriodVertexBound
open D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators (divisorLcm divisor_lcm_pos)
open D5.S3.LinearAlgebra.Matrix.SmallOrderBinaryDeterminants (det_natAbs_le_nine)

private theorem eventual_half_step {m : ℕ}
    (M : Finset (Finset (Fin 7))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2 * (n + 2520) + 1) = floorGap M rows (2 * n + 1) := by
  obtain ⟨s, u, _, box, lower, upper⟩ :=
    OddPeriodScoreWitness.axis_shift_witness M ⟨_, (rows 0).property⟩ 9
      (fun A signs B x extreme interior =>
        unit_box_vertex_lcm_clears_of_bound A signs B x extreme interior
          (fun _ small D binary =>
            det_natAbs_le_nine (by simpa only [Fintype.card_fin] using small) D binary))
  have scale : divisorLcm 9 = 2520 := by decide +kernel
  rw [scale] at box upper
  have positive : 0 < (2520 : ℕ) := by decide
  exact OddPeriodScoreWitness.floor_gap_eventual_period_of_shift M rows complete
    2520 positive s u box lower upper

/-- Radius step 5040 works on seven axes from the existing explicit common onset. -/
theorem physical_step5040_at_explicit_onset {d m : ℕ}
    (L R : Fin d → ℕ) (D : ℕ) (e : Fin 7 ≃ Axis L R)
    (M : Finset (Finset (Fin 7))) (rows : Fin (m + 1) → ↥M)
    (reachable : (feasibleVectors L R D).Nonempty) (enough : 7 ≤ D)
    (cover : ExactCover L R D e M) (complete : Function.Surjective rows)
    (n : ℕ) (large : halfPeriod 7 * smallBound 7 ≤ n) (first next : ℕ)
    (firstLeast : IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first)
    (nextLeast : IsLeast {t | AttainableBy L R (2 * (n + 2520) + 1 + 1) D t} next) :
    physicalGap D M rows (2 * (n + 2520) + 1) next =
      physicalGap D M rows (2 * n + 1) first := by
  rw [Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ nextLeast,
    Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ firstLeast]
  exact ScoreGapPeriodicity.period_at_fixed_onset (fun a => floorGap M rows (2 * a + 1))
    (divisor_lcm_pos _) (explicit_common_odd_onset 7 M m rows complete)
    (eventual_half_step M rows complete) n large

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisBinaryMinorPeriod
