/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PellClockRate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PellClockRate
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Exact Pell plateaux for the optimal reset gain of the three-state clock. -/
import D5.S1.Words.Mechanical.SilverSlopeAbelianPellArithmetic
import D5.S3.Combinatorics.Graph.Walks.Q61Clock.Q61DiminishingClock

/-! The exact Pell plateau law for the three-state reset clock.
Starting from the reset profile, a word of `n` unmarked letters followed by
one mark has physical length `n + 1`. The clock optimum is the running
minimum of 1 and the distances of the first `n` rotation points to the integers. -/

namespace Q61PellClockRate

open D5.S1.Recurrence.PellCompanionGcd (P pell_companion_step companion_odd)
open D5.S1.Words.Mechanical (silverSlope silverPell_error_formula silver_best_approximation)
open Q61ClosedCircleTransfer (theta theta_bounds)
open Q61DiminishingClock

private theorem theta_eq_silverSlope : theta = silverSlope := rfl

private theorem pell_succ_pos (k : ℕ) : 0 < P (k + 1) := by
  have hstep := (pell_companion_step k).1
  obtain ⟨j, hj⟩ := companion_odd k
  omega

private theorem pell_power_le_orbitDistance (k j : ℕ) (hj : 0 < j)
    (hjP : j < P (k + 2)) :
    theta ^ (k + 1) ≤ orbitDistance j := by
  rw [orbitDistance_eq_abs_sub_round, theta_eq_silverSlope]
  exact silver_best_approximation k j hj hjP (round ((j : ℝ) * silverSlope))

private theorem orbitDistance_pell (k : ℕ) (hP : P (k + 1) < P (k + 2)) :
    orbitDistance (P (k + 1)) = theta ^ (k + 1) := by
  refine le_antisymm ?_ (pell_power_le_orbitDistance k _ (pell_succ_pos k) hP)
  rw [orbitDistance_eq_abs_sub_round]
  calc
    _ ≤ |(P (k + 1) : ℝ) * theta - ((P k : ℤ) : ℝ)| :=
      round_le ((P (k + 1) : ℝ) * theta) (P k : ℤ)
    _ = theta ^ (k + 1) := by
      rw [Int.cast_natCast, theta_eq_silverSlope, silverPell_error_formula k,
        ← theta_eq_silverSlope]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos theta_bounds.1]

private theorem pell_power_le_optimalGain (k n : ℕ) (hn : n < P (k + 2)) :
    theta ^ (k + 1) ≤ optimalGain n := by
  induction n with
  | zero => exact pow_le_one₀ theta_bounds.1.le theta_bounds.2.le
  | succ n ih =>
      rw [optimalGain]
      exact le_min (ih (Nat.lt_of_succ_lt hn))
        (pell_power_le_orbitDistance k (n + 1) (Nat.succ_pos n) hn)

/-- The exact reset gain on the Pell plateau `[P (k + 1), P (k + 2))`. -/
theorem optimalGain_eq_pell_plateau (k n : ℕ)
    (hn₁ : P (k + 1) ≤ n) (hn₂ : n < P (k + 2)) :
    optimalGain n = theta ^ (k + 1) := by
  refine le_antisymm ?_ (pell_power_le_optimalGain k n hn₂)
  have hanti : Antitone optimalGain :=
    antitone_nat_of_succ_le fun _ => min_le_left _ _
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (pell_succ_pos k).ne'
  calc
    optimalGain n ≤ optimalGain (P (k + 1)) := hanti hn₁
    _ ≤ orbitDistance (P (k + 1)) := by rw [hj]; exact min_le_right _ _
    _ = theta ^ (k + 1) := orbitDistance_pell k (hn₁.trans_lt hn₂)

end Q61PellClockRate
