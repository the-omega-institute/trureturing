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
import Mathlib.Algebra.Ring.Periodic

/-! A smaller sufficient period on seven reachable bilateral axes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisBinaryMinorPeriod

open Finset CooperativeFillTime ConvexFillRate
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FiniteOddRadiusOnset UniformOddRadiusPeriod OddPeriodVertexBound
open OddRadiusOneExceptionEventual (grid_threshold_real)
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
  refine ScoreGapPeriodicity.eventual_floor_gap_period
    (fun n => sSup (realScores M (2 * n + 1) rows))
    (fun n => (groupedBest M (2 * n + 1) rows).getD 0) 2520 positive (2 * s) 7 ?_ ?_ ?_ ?_
  · intro n
    obtain ⟨g, hg⟩ := ArbitraryCoverOddPeriod.Score.grid_score_exists M rows complete n
    have feasible := grid_threshold_real M rows (2 * n + 1) complete g ⟨g, hg, le_rfl⟩
    have bounded := (ArbitraryCoverOddPeriod.Score.real_interval_scores M rows complete (2 * n + 1)).2
    simpa only [hg, Option.getD] using le_csSup bounded feasible
  · intro n
    have estimate := ArbitraryCoverOddPeriod.Score.real_score_upper M rows complete 2520
      positive s upper n
    rw [mul_comm (2 : ℝ) n, mul_assoc] at estimate
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] using estimate
  · intro n
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      ArbitraryCoverOddPeriod.Score.real_score_shift M rows complete n 2520 u s box lower
  · exact fun n => ArbitraryCoverOddPeriod.Score.grid_score_shift M rows complete n 2520 u s box lower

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
  let q := halfPeriod 7
  let gap (j : ℕ) := floorGap M rows (2 * (n + j) + 1)
  have period : Function.Periodic gap q := fun j => by
    simpa only [gap, q, Nat.add_assoc] using
      explicit_common_odd_onset 7 M m rows complete (n + j) (by omega)
  obtain ⟨J, eventual⟩ := eventual_half_step M rows complete
  have far : J ≤ n + J * q := by
    have size := Nat.mul_le_mul_left J (show 1 ≤ q from divisor_lcm_pos _)
    simpa only [Nat.mul_one] using size.trans (Nat.le_add_left (J * q) n)
  have advance : Function.Periodic gap (J * q) := period.nat_mul J
  change gap 2520 = gap 0
  calc
    gap 2520 = gap (2520 + J * q) := (advance 2520).symm
    _ = gap (J * q) := by
      rw [Nat.add_comm 2520 (J * q)]
      simpa only [gap, Nat.add_assoc] using eventual (n + J * q) far
    _ = gap 0 := by simpa only [zero_add] using advance 0

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisBinaryMinorPeriod
