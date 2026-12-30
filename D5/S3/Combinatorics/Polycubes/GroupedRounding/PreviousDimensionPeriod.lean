/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/PreviousDimensionPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One fewer free coordinate bounds the common radius step at the explicit onset. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
import Mathlib.Algebra.Ring.Periodic

/-! A dimension bound for the eventual radius step, valid from the explicit uniform onset. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.PreviousDimensionPeriod

open Finset CooperativeFillTime ConvexFillRate
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FiniteOddRadiusOnset UniformOddRadiusPeriod OddPeriodVertexBound
open OddRadiusOneExceptionEventual (grid_threshold_real)
open D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators (divisor_lcm_pos)

private theorem grouped_eventual_smaller_period {k m : ℕ} (positive : 0 < k)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2 * (n + halfPeriod (k - 1)) + 1) = floorGap M rows (2 * n + 1) := by
  obtain ⟨s, u, _, box, lower, upper⟩ :=
    OddPeriodScoreWitness.homogeneous_shift_witness positive M ⟨_, (rows 0).property⟩
  let p := halfPeriod (k-1)
  have ppos : 0 < p := divisor_lcm_pos _
  refine ScoreGapPeriodicity.eventual_floor_gap_period
    (fun n => sSup (realScores M (2*n+1) rows))
    (fun n => (groupedBest M (2*n+1) rows).getD 0) p ppos (2*s) k ?_ ?_ ?_ ?_
  · intro n
    obtain ⟨G, hG⟩ := ArbitraryCoverOddPeriod.Score.grid_score_exists M rows complete n
    have feasible := grid_threshold_real M rows (2*n+1) complete G ⟨G,hG,le_rfl⟩
    have bounded := (ArbitraryCoverOddPeriod.Score.real_interval_scores M rows complete (2*n+1)).2
    simpa only [hG, Option.getD] using le_csSup bounded feasible
  · intro n
    have estimate := ArbitraryCoverOddPeriod.Score.real_score_upper M rows complete p ppos s upper n
    rw [mul_comm (2 : ℝ) n, mul_assoc] at estimate
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] using estimate
  · intro n
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      ArbitraryCoverOddPeriod.Score.real_score_shift M rows complete n p u s box lower
  · exact fun n => ArbitraryCoverOddPeriod.Score.grid_score_shift M rows complete n p u s box lower

private theorem grouped_smaller_period_at_onset {k m : ℕ} (positive : 0 < k)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∀ n ≥ halfPeriod k * smallBound k,
      floorGap M rows (2 * (n + halfPeriod (k - 1)) + 1) = floorGap M rows (2 * n + 1) := by
  intro n large
  let q := halfPeriod k
  let p := halfPeriod (k - 1)
  let gap (j : ℕ) := floorGap M rows (2 * (n + j) + 1)
  have period : Function.Periodic gap q := fun j => by
    simpa only [gap, q, Nat.add_assoc] using
      explicit_common_odd_onset k M m rows complete (n + j) (by omega)
  obtain ⟨J, eventual⟩ := grouped_eventual_smaller_period positive M rows complete
  have far : J ≤ n + J * q := by
    have size := Nat.mul_le_mul_left J (show 1 ≤ q from divisor_lcm_pos _)
    simpa only [Nat.mul_one] using size.trans (Nat.le_add_left (J * q) n)
  have advance : Function.Periodic gap (J * q) := period.nat_mul J
  change gap p = gap 0
  calc
    gap p = gap (p + J * q) := (advance p).symm
    _ = gap (J * q) := by
      rw [Nat.add_comm p (J * q)]
      simpa only [gap, p, Nat.add_assoc] using eventual (n + J * q) far
    _ = gap 0 := by simpa only [zero_add] using advance 0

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
