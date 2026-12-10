/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExpectationLimits
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExpectationLimits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Basic, mathlib/module/Mathlib.Data.Nat.Choose.Cast]
   utility: none
   digest: Limits of the first four trace expectations on the binomial graph law. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.ExactMoments
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecificLimits.Basic

/-! Limits of the first four trace expectations on the binomial graph law. -/

open MeasureTheory Filter
open scoped unitInterval Topology
set_option autoImplicit false

namespace Jadav42427
noncomputable section

private theorem eventually_two_le : ∀ᶠ n : ℕ in atTop, 2 ≤ n :=
  eventually_ge_atTop 2

private theorem invNat_limit : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem invSqrtNat_limit :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem choose_ratio_limit :
    Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub invNat_limit

private theorem choose_pred_ratio_limit :
    Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (invNat_limit.const_mul 2)

theorem centerAdj_cube_expectation_limit (p : I) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      normTrace 3 (centerAdj p G) ∂graphLaw (Fin n) p) atTop (𝓝 0) := by
  simpa only [integral_centerAdj_cube] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

theorem centerLap_cube_expectation_limit (p : I) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      normTrace 3 (centerLap p G) ∂graphLaw (Fin n) p) atTop (𝓝 0) := by
  have h := (choose_ratio_limit.mul invSqrtNat_limit).const_mul (4 * bernMoment p 3)
  simp only [mul_zero] at h
  refine h.congr' (eventually_two_le.mono fun n hn ↦ ?_)
  dsimp only
  rw [integral_centerLap_cube, Fintype.card_fin, Nat.cast_choose_two]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [show (Real.sqrt (n : ℝ))⁻¹ ^ 3 = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)⁻¹ by
    rw [pow_succ', inv_pow, hs]]
  field_simp
  ring

private theorem fourth_limit (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)^3)⁻¹ *
      (a * (n.choose 2 : ℝ) + b * (n : ℝ) * ((n - 1).choose 2 : ℝ))) atTop (𝓝 (b / 2)) := by
  have h := ((choose_ratio_limit.mul invNat_limit).const_mul (a / 2)).add
    ((choose_ratio_limit.mul choose_pred_ratio_limit).const_mul (b / 2))
  simp only [mul_zero, mul_one, zero_add] at h
  refine h.congr' (eventually_two_le.mono fun n hn ↦ ?_)
  dsimp only
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring

theorem centerAdj_four_expectation_limit (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      normTrace 4 (centerAdj p G) ∂graphLaw (Fin n) p) atTop (𝓝 2) := by
  simp only [integral_centerAdj_four p hp hq, Fintype.card_fin]
  convert fourth_limit (2 * bernMoment p 4) 4 using 1
  norm_num

theorem centerLap_four_expectation_limit (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      normTrace 4 (centerLap p G) ∂graphLaw (Fin n) p) atTop (𝓝 9) := by
  simp only [integral_centerLap_four p hp hq, Fintype.card_fin]
  convert fourth_limit (16 * bernMoment p 4) 18 using 1
  norm_num

private theorem second_limit (a : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)^2)⁻¹ * (n.choose 2 : ℝ) * a) atTop (𝓝 (a / 2)) := by
  have h := choose_ratio_limit.const_mul (a / 2)
  simp only [mul_one] at h
  refine h.congr' (eventually_two_le.mono fun n hn ↦ ?_)
  dsimp only
  rw [Nat.cast_choose_two]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

theorem centerAdj_sq_expectation_limit (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      normTrace 2 (centerAdj p G) ∂graphLaw (Fin n) p) atTop (𝓝 1) := by
  simp only [integral_centerAdj_sq p hp hq, Fintype.card_fin]
  convert second_limit 2 using 1
  norm_num

theorem centerLap_sq_expectation_limit (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      normTrace 2 (centerLap p G) ∂graphLaw (Fin n) p) atTop (𝓝 2) := by
  simp only [integral_centerLap_sq p hp hq, Fintype.card_fin]
  convert second_limit 4 using 1
  norm_num

end
end Jadav42427
