/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common eventual six-axis odd-radius shifts are exactly the multiples of 120. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses

/-! The exact common period on reachable six-axis rectangles. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod

open Finset CooperativeFillTime ConvexFillRate
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FiniteOddRadiusOnset UniformOddRadiusPeriod OddPeriodVertexBound
open OddRadiusOneExceptionEventual (grid_threshold_real)

private theorem six_axis_grouped_eventual_period {m : ℕ}
    (M : Finset (Finset (Fin 6))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∃ K : ℕ, ∀ n ≥ K, floorGap M rows (2 * (n + 60) + 1) = floorGap M rows (2 * n + 1) := by
  obtain ⟨s, u, _, box, lower, upper⟩ :=
    OddPeriodScoreWitness.homogeneous_shift_witness (by decide) M ⟨_, (rows 0).property⟩
  have scale : halfPeriod (6 - 1) = 60 := by decide +kernel
  rw [scale] at box upper
  have positive : 0 < (60 : ℕ) := by decide
  refine ScoreGapPeriodicity.eventual_floor_gap_period
    (fun n => sSup (realScores M (2 * n + 1) rows))
    (fun n => (groupedBest M (2 * n + 1) rows).getD 0) 60 positive (2 * s) 6 ?_ ?_ ?_ ?_
  · intro n
    obtain ⟨G, hG⟩ := ArbitraryCoverOddPeriod.Score.grid_score_exists M rows complete n
    have feasible := grid_threshold_real M rows (2 * n + 1) complete G ⟨G, hG, le_rfl⟩
    have upperR := (ArbitraryCoverOddPeriod.Score.real_interval_scores M rows complete (2 * n + 1)).2
    simpa only [hG, Option.getD] using le_csSup upperR feasible
  · intro n
    have estimate := ArbitraryCoverOddPeriod.Score.real_score_upper M rows complete 60 positive s upper n
    rw [mul_comm (2 : ℝ) n, mul_assoc] at estimate
    simpa only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] using estimate
  · intro n
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      ArbitraryCoverOddPeriod.Score.real_score_shift M rows complete n 60 u s box lower
  · exact fun n => ArbitraryCoverOddPeriod.Score.grid_score_shift M rows complete n 60 u s box lower

private theorem period_at_fixed_onset {α : Type*} (f : ℕ → α) {p q K : ℕ}
    (positive : 0 < q) (period : ∀ n ≥ K, f (n + q) = f n)
    (eventual : ∃ J : ℕ, ∀ n ≥ J, f (n + p) = f n) :
    ∀ n ≥ K, f (n + p) = f n := by
  obtain ⟨J, stable⟩ := eventual
  have advance (n : ℕ) (hn : K ≤ n) (j : ℕ) : f (n + q * j) = f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (period _ (hn.trans (Nat.le_add_right _ _))).trans ih
  have enough : J ≤ q * J := by
    simpa using Nat.mul_le_mul_right J (show 1 ≤ q by omega)
  intro n hn
  calc
    f (n + p) = f (n + p + q * J) := (advance _ (by omega) J).symm
    _ = f (n + q * J + p) := by congr 1; omega
    _ = f (n + q * J) := stable _ (by omega)
    _ = f n := advance n hn J

private theorem six_axis_grouped_period_at_explicit_onset {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) :
    ∀ n ≥ halfPeriod 6 * smallBound 6,
      floorGap M rows (2 * (n + 60) + 1) = floorGap M rows (2 * n + 1) := by
  have positive : 0 < halfPeriod 6 :=
    D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators.divisor_lcm_pos _
  exact period_at_fixed_onset (fun a => floorGap M rows (2 * a + 1)) positive
    (explicit_common_odd_onset 6 M m rows complete)
    (six_axis_grouped_eventual_period M rows complete)

theorem six_axis_period_at_explicit_onset {d m : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin 6 ≃ Axis L R) (M : Finset (Finset (Fin 6))) (rows : Fin (m + 1) → ↥M)
    (reach : (feasibleVectors L R D).Nonempty) (distance : 6 ≤ D)
    (exact : ExactCover L R D e M) (complete : Function.Surjective rows)
    (n : ℕ) (large : halfPeriod 6 * smallBound 6 ≤ n) :
    ∃ first next,
      IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first ∧
      IsLeast {t | AttainableBy L R (2 * (n + 60) + 1 + 1) D t} next ∧
      physicalGap D M rows (2 * (n + 60) + 1) next = physicalGap D M rows (2 * n + 1) first := by
  have axes : (bilateralAxes L R).card = 6 := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, ticks, least, _⟩ := optimal_fill_rate L R D (axes ▸ distance) reach
  have first := least (2 * n + 1 + 1) (by omega)
  have next := least (2 * (n + 60) + 1 + 1) (by omega)
  have firstLeast : IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} _ :=
    ⟨first.1, first.2.1⟩
  have nextLeast : IsLeast {t | AttainableBy L R (2 * (n + 60) + 1 + 1) D t} _ :=
    ⟨next.1, next.2.1⟩
  refine ⟨_, _, firstLeast, nextLeast, ?_⟩
  rw [Gap.physicalGap_eq_floorGap L R D e reach distance M rows complete exact _ _ firstLeast,
    Gap.physicalGap_eq_floorGap L R D e reach distance M rows complete exact _ _ nextLeast]
  exact six_axis_grouped_period_at_explicit_onset M rows complete n large

theorem physicalCommonPeriod_six_iff_dvd (p : ℕ) : PhysicalCommonPeriod 6 p ↔ 60 ∣ p := by
  constructor
  · intro common
    have divides :=
      SixAxisPeriodWitnesses.ThreeWitnesses.every_common_period_multiple_of_120 p common
    omega
  · rintro ⟨a, rfl⟩
    refine ⟨halfPeriod 6 * smallBound 6, ?_⟩
    intro d L R D e M m rows reach distance exact complete n large first next firstLeast nextLeast
    rw [Gap.physicalGap_eq_floorGap L R D e reach distance M rows complete exact _ _ firstLeast,
      Gap.physicalGap_eq_floorGap L R D e reach distance M rows complete exact _ _ nextLeast]
    clear firstLeast nextLeast
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (six_axis_grouped_period_at_explicit_onset M rows complete _
        (large.trans (Nat.le_add_right _ _))).trans ih


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
