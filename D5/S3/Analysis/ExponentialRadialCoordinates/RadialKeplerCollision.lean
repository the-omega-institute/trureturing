/- GID: D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision
   generality: I
   mirror-B: D5/B/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/slepianphilcox2021cycloidalcollapse]
   utility: none
   digest: The cycloidal remaining-time law and its sharp weighted binomial tails. -/

import D5.S3.Analysis.ExponentialRadialCoordinates
import D5.S3.Analytic.OriginalHalfBinomialIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The radius-normalized remaining time for the closed radial Kepler cycloid. -/

set_option autoImplicit false

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators Topology

namespace OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision

open D5.S3.Analytic.OriginalHalfBinomialIntegral (b b_nonneg b_succ b_le_one binomial_hasSum)

/-- Dimensionless remaining time in terms of the remaining radius fraction. -/
def remainingTime (ρ : ℝ) : ℝ :=
  (2 / π) * (arcsin (sqrt ρ) - sqrt (ρ * (1 - ρ)))

/-- The coefficient of the radius-normalized remaining time. -/
def coefficient (n : ℕ) : ℝ := 4 * b n / (π * (2 * (n : ℝ) + 3))

/-- The normalized profile, extended at collision. -/
def normalizedProfile (ρ : ℝ) : ℝ :=
  if ρ = 0 then coefficient 0 else remainingTime ρ / (ρ * sqrt ρ)

/-- The truncation retaining the terms of degree less than `N`. -/
def truncation (N : ℕ) (ρ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, coefficient n * ρ ^ n

/-- The shifted Taylor series extending the quotient of the error by the first omitted power. -/
def normalizedTail (N : ℕ) (ρ : ℝ) : ℝ :=
  ∑' k : ℕ, coefficient (N + k) * ρ ^ k

/-- The cycloidal time remaining agrees with the eliminated radius law through both endpoints. -/
theorem cycloidal_remainingTime {M η : ℝ} (hM : 0 < M) (hη : η ∈ Icc 0 π) :
    let ρ := cycloidalRadius M η / (2 * M)
    ρ ∈ Icc 0 1 ∧
      (cycloidalTime M π - cycloidalTime M η) / cycloidalTime M π = remainingTime ρ := by
  have hr : cycloidalRadius M η / (2 * M) = (1 + cos η) / 2 := by
    unfold cycloidalRadius
    field_simp
  have hx : sqrt ((1 + cos η) / 2) = sin ((π - η) / 2) := by
    rw [sin_half_eq_sqrt (by linarith [hη.2]) (by linarith [hη.1, pi_pos]), cos_pi_sub]
    ring_nf
  have hy : sqrt (((1 + cos η) / 2) * (1 - (1 + cos η) / 2)) = sin η / 2 := by
    have he : ((1 + cos η) / 2) * (1 - (1 + cos η) / 2) = (sin η / 2) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq η]
    rw [he, sqrt_sq (div_nonneg (sin_nonneg_of_nonneg_of_le_pi hη.1 hη.2) (by norm_num))]
  dsimp
  rw [hr]
  refine ⟨⟨by linarith [neg_one_le_cos η], by linarith [cos_le_one η]⟩, ?_⟩
  rw [(cycloidal_endpoints M).2.2.2, remainingTime, hx, hy,
    arcsin_sin (by linarith [hη.2, pi_pos]) (by linarith [hη.1]), cycloidalTime]
  field_simp
  ring

private theorem coefficient_pos (n : ℕ) : 0 < coefficient n := by
  unfold coefficient b
  have hb : (0 : ℝ) < (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos n
  positivity

-- The coefficient is bounded by a telescoping difference of the original kernel.
private theorem summable_coefficient : Summable coefficient := by
  apply summable_of_sum_range_le (c := 4 / π * b 0) (fun n => (coefficient_pos n).le)
  intro N
  have ht (n : ℕ) :
      coefficient n ≤ (4 / π) * (b n - b (n + 1)) := by
    rw [b_succ]
    have he : b n - (2 * (n : ℝ) + 1) / (2 * n + 2) * b n =
        b n / (2 * (n : ℝ) + 2) := by
      field_simp
      ring
    rw [he, coefficient, ← div_div]
    rw [show 4 * b n / π = (4 / π) * b n by ring, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (b_nonneg n) (by positivity) (by linarith))
      (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.range N, (4 / π) * (b n - b (n + 1)) :=
      Finset.sum_le_sum fun n _ => ht n
    _ = (4 / π) * (b 0 - b N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (b_nonneg N)) (by positivity)

private theorem summable_shift (N : ℕ) : Summable (fun k => coefficient (N + k)) := by
  simpa only [Nat.add_comm N] using (summable_nat_add_iff N).2 summable_coefficient

private theorem tail_bound (N k : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    ‖coefficient (N + k) * ρ ^ k‖ ≤ coefficient (N + k) := by
  rw [Real.norm_of_nonneg (mul_nonneg (coefficient_pos _).le (pow_nonneg hρ.1 _))]
  exact mul_le_of_le_one_right (coefficient_pos _).le (pow_le_one₀ hρ.1 hρ.2)

private theorem summable_tail (N : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    Summable (fun k => coefficient (N + k) * ρ ^ k) :=
  ((summable_shift N).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => tail_bound N k hρ)).of_norm

private theorem continuousOn_tail (N : ℕ) : ContinuousOn (normalizedTail N) (Icc 0 1) :=
  continuousOn_tsum
    (fun k => (continuous_const.mul (continuous_id.pow k)).continuousOn)
    (summable_shift N) (fun k _ hρ => tail_bound N k hρ)

private theorem tail_zero (N : ℕ) : normalizedTail N 0 = coefficient N := by
  unfold normalizedTail
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

private theorem hasDerivAt_primitive {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun x => (arcsin x - x * sqrt (1 - x ^ 2)) / 2)
      (t ^ 2 / sqrt (1 - t ^ 2)) t := by
  have hq : 0 < 1 - t ^ 2 := sub_pos.mpr (sq_lt_one_iff_abs_lt_one _ |>.mpr
    (by rwa [abs_of_nonneg ht]))
  have hs := sqrt_pos.mpr hq
  have hd := (((hasDerivAt_id t).pow 2).const_sub 1).sqrt hq.ne'
  have ha := hasDerivAt_arcsin (by linarith : t ≠ -1) ht1.ne
  convert (ha.sub ((hasDerivAt_id t).mul hd)).div_const 2 using 1
  · rfl
  change t ^ 2 / sqrt (1 - t ^ 2) =
    (1 / sqrt (1 - t ^ 2) -
      (1 * sqrt (1 - t ^ 2) + t * (-(2 * t ^ 1 * 1) / (2 * sqrt (1 - t ^ 2))))) / 2
  field_simp [hs.ne']
  nlinarith only [sq_sqrt hq.le]

private theorem integral_hasSum {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => b n * x ^ (2 * n + 3) / (2 * (n : ℝ) + 3))
      ((arcsin x - x * sqrt (1 - x ^ 2)) / 2) := by
  have hg := summable_geometric_of_lt_one (sq_nonneg x)
    ((sq_lt_one_iff_abs_lt_one x).mpr (by rwa [abs_of_nonneg hx]))
  have ht {t : ℝ} (ht : t ∈ uIcc 0 x) : t ∈ Icc 0 x := by rwa [uIcc_of_le hx] at ht
  have hq {t : ℝ} (ht' : t ∈ uIcc 0 x) : t ^ 2 < 1 :=
    (sq_lt_one_iff_abs_lt_one t).mpr (by
      rw [abs_of_nonneg (ht ht').1]
      exact (ht ht').2.trans_lt hx1)
  have hkernel : ContinuousOn (fun t : ℝ => t ^ 2 / sqrt (1 - t ^ 2)) (uIcc 0 x) :=
    (continuous_id.pow 2).continuousOn.div
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn)
      (fun t ht' => (sqrt_pos.mpr (sub_pos.mpr (hq ht'))).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht' => hasDerivAt_primitive (ht ht').1 ((ht ht').2.trans_lt hx1))
    hkernel.intervalIntegrable
  simp only [arcsin_zero, zero_mul, sub_zero, zero_div] at hi
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := x)
    (F := fun (n : ℕ) (t : ℝ) => b n * t ^ (2 * n + 2))
    (f := fun t => t ^ 2 / sqrt (1 - t ^ 2))
    (fun n _ => (x ^ 2) ^ n)
    (fun n => (continuous_const.mul (continuous_id.pow _)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t ht' => by
      obtain ⟨ht0, htx⟩ := ht (uIoc_subset_uIcc ht')
      rw [Real.norm_of_nonneg (mul_nonneg (b_nonneg n) (pow_nonneg ht0 _)),
        pow_add, pow_mul t]
      calc
        _ ≤ (t ^ 2) ^ n * t ^ 2 := mul_le_of_le_one_left (by positivity) (b_le_one n)
        _ ≤ (x ^ 2) ^ n := (mul_le_of_le_one_right (by positivity)
            ((hq (uIoc_subset_uIcc ht')).le)).trans
              (pow_le_pow_left₀ (sq_nonneg t) (pow_le_pow_left₀ ht0 htx 2) n))
    (ae_of_all _ fun _ _ => hg) intervalIntegrable_const
    (ae_of_all _ fun t ht' => by
      have hh := binomial_hasSum (t ^ 2) (sq_nonneg t) (hq (uIoc_subset_uIcc ht'))
      simpa only [pow_add, pow_mul t, mul_assoc, one_div, div_eq_mul_inv, one_mul, mul_comm (t ^ 2)]
        using hh.mul_right (t ^ 2))
  rw [hi] at h
  convert h using 1
  ext n
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [show 2 * n + 2 + 1 = 2 * n + 3 by omega,
    zero_pow (by omega : 2 * n + 3 ≠ 0), sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem series_time :
    EqOn (fun ρ => (ρ * sqrt ρ) * normalizedTail 0 ρ) remainingTime (Icc 0 1) := by
  have hi : EqOn (fun ρ => (ρ * sqrt ρ) * normalizedTail 0 ρ) remainingTime (Ioo 0 1) := by
    intro ρ hρ
    have hx : sqrt ρ < 1 := by simpa using sqrt_lt_sqrt hρ.1.le hρ.2
    have hroot : sqrt (ρ * (1 - ρ)) = sqrt ρ * sqrt (1 - (sqrt ρ) ^ 2) := by
      rw [sq_sqrt hρ.1.le, sqrt_mul hρ.1.le]
    have hs := (integral_hasSum (sqrt_nonneg ρ) hx).mul_left (4 / π)
    have heq (n : ℕ) :
        4 / π * (b n * sqrt ρ ^ (2 * n + 3) / (2 * (n : ℝ) + 3)) =
          (ρ * sqrt ρ) * (coefficient n * ρ ^ n) := by
      have hcube : sqrt ρ ^ 3 = ρ * sqrt ρ := by
        calc
          sqrt ρ ^ 3 = sqrt ρ ^ 2 * sqrt ρ := pow_succ _ 2
          _ = _ := by rw [sq_sqrt hρ.1.le]
      rw [pow_add, pow_mul (sqrt ρ) 2, sq_sqrt hρ.1.le, hcube, coefficient, div_mul_eq_div_div]
      ring
    have hs' : HasSum (fun n => (ρ * sqrt ρ) * (coefficient n * ρ ^ n)) (remainingTime ρ) := by
      convert hs using 1
      · ext n
        exact (heq n).symm
      · rw [remainingTime, hroot]
        ring
    simpa only [normalizedTail, Nat.zero_add, tsum_mul_left] using hs'.tsum_eq
  have hc : ContinuousOn (fun ρ : ℝ => (ρ * sqrt ρ) * normalizedTail 0 ρ) (Icc 0 1) :=
    (continuous_id.mul continuous_sqrt).continuousOn.mul (continuousOn_tail 0)
  have hd : Continuous remainingTime := by unfold remainingTime; fun_prop
  rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hc ⊢
  intro ρ hρ
  exact le_antisymm (le_on_closure (fun r hr => (hi hr).le) hc hd.continuousOn hρ)
    (le_on_closure (fun r hr => (hi hr).ge) hd.continuousOn hc hρ)

/-- Absolute convergence and the exact normalized profile on the closed physical interval. -/
theorem normalizedProfile_hasSum {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    Summable (fun n : ℕ => ‖coefficient n * ρ ^ n‖) ∧
      HasSum (fun n : ℕ => coefficient n * ρ ^ n) (normalizedProfile ρ) := by
  have ha : Summable (fun n : ℕ => ‖coefficient n * ρ ^ n‖) :=
    summable_coefficient.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by simpa only [Nat.zero_add] using tail_bound 0 n hρ)
  have he : normalizedTail 0 ρ = normalizedProfile ρ := by
    by_cases hz : ρ = 0
    · simp [hz, tail_zero, normalizedProfile]
    · have hp : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hz)
      rw [normalizedProfile, ite_eq_right hz]
      apply (eq_div_iff (mul_pos hp (sqrt_pos.mpr hp)).ne').2
      exact (mul_comm _ _).trans (series_time hρ)
  refine ⟨ha, ?_⟩
  rw [← he]
  simpa only [normalizedTail, Nat.zero_add] using ha.of_norm.hasSum

private theorem remainingTime_one : remainingTime 1 = 1 := by
  simp [remainingTime, pi_ne_zero]

private theorem tail_factor (N : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    normalizedProfile ρ - truncation N ρ = ρ ^ N * normalizedTail N ρ := by
  have hs := (normalizedProfile_hasSum hρ).2
  have he (k : ℕ) : coefficient (k + N) * ρ ^ (k + N) =
      ρ ^ N * (coefficient (N + k) * ρ ^ k) := by
    rw [pow_add, Nat.add_comm k N]
    ring
  have h := (hasSum_nat_add_iff' N).mpr hs
  exact h.tsum_eq.symm.trans ((tsum_congr he).trans tsum_mul_left)

/-- The normalized remainder extends continuously, increases strictly, and has exact endpoints. -/
theorem normalizedTail_spec (N : ℕ) :
    ContinuousOn (normalizedTail N) (Icc 0 1) ∧
      StrictMonoOn (normalizedTail N) (Icc 0 1) ∧
      normalizedTail N 0 = coefficient N ∧ normalizedTail N 1 = 1 - truncation N 1 ∧
      ∀ ρ ∈ Ioc (0 : ℝ) 1,
        normalizedTail N ρ = (normalizedProfile ρ - truncation N ρ) / ρ ^ N := by
  refine ⟨continuousOn_tail N, ?_, tail_zero N, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Summable.tsum_lt_tsum (i := 1) _ _ (summable_tail N hx) (summable_tail N hy)
    · intro k
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le k) (coefficient_pos _).le
    · simp only [pow_one]
      exact mul_lt_mul_of_pos_left hxy (coefficient_pos _)
  · simpa [normalizedProfile, remainingTime_one] using
      (tail_factor N (show (1 : ℝ) ∈ Icc 0 1 by simp)).symm
  · intro ρ hρ
    exact (eq_div_iff (pow_pos hρ.1 N).ne').2
      ((mul_comm _ _).trans (tail_factor N ⟨hρ.1.le, hρ.2⟩).symm)

/-- The sharp uniform coefficient bounds, including collision and release. -/
theorem sharp_remainder_bounds (N : ℕ) (L U : ℝ) :
    (∀ ρ ∈ Icc (0 : ℝ) 1,
      L * ρ ^ N ≤ normalizedProfile ρ - truncation N ρ ∧
      normalizedProfile ρ - truncation N ρ ≤ U * ρ ^ N) ↔
        L ≤ coefficient N ∧ 1 - truncation N 1 ≤ U := by
  obtain ⟨hc, hm, h0, h1, _⟩ := normalizedTail_spec N
  have hz : (0 : ℝ) ∈ Icc 0 1 := by simp
  have ho : (1 : ℝ) ∈ Icc 0 1 := by simp
  constructor
  · intro h
    have hL : ∀ ρ ∈ Ioo (0 : ℝ) 1, L ≤ normalizedTail N ρ := by
      intro ρ hρ
      have hh := (h ρ ⟨hρ.1.le, hρ.2.le⟩).1
      rw [tail_factor N ⟨hρ.1.le, hρ.2.le⟩, mul_comm (ρ ^ N) (normalizedTail N ρ)] at hh
      exact le_of_mul_le_mul_right hh (pow_pos hρ.1 N)
    rw [← h0]
    refine ⟨le_on_closure hL continuousOn_const
      (by rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
      (by rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]), ?_⟩
    simpa [tail_factor N ho, h1] using (h 1 ho).2
  · rintro ⟨hL, hU⟩ ρ hρ
    rw [tail_factor N hρ, mul_comm (ρ ^ N)]
    have hl := hm.monotoneOn hz hρ hρ.1
    have hu := hm.monotoneOn hρ ho hρ.2
    rw [h0] at hl
    rw [h1] at hu
    exact ⟨mul_le_mul_of_nonneg_right (hL.trans hl) (pow_nonneg hρ.1 _),
      mul_le_mul_of_nonneg_right (hu.trans hU) (pow_nonneg hρ.1 _)⟩

/-- The direct time bound with the collision exponent and both optimal constants. -/
theorem remainingTime_bounds {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    (4 / (3 * π)) * (ρ * sqrt ρ) ≤ remainingTime ρ ∧
      remainingTime ρ ≤ ρ * sqrt ρ := by
  have ha : coefficient 0 = 4 / (3 * π) := by simp [coefficient, b, mul_comm π]
  have hn := (sharp_remainder_bounds 0 (4 / (3 * π)) 1).2 (by simp [ha, truncation]) ρ hρ
  have hs : normalizedTail 0 ρ = normalizedProfile ρ := by
    simpa only [normalizedTail, Nat.zero_add] using (normalizedProfile_hasSum hρ).2.tsum_eq
  have ht : (ρ * sqrt ρ) * normalizedTail 0 ρ = remainingTime ρ := series_time hρ
  rw [← ht, hs]
  simp only [truncation, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hn
  have hr : 0 ≤ ρ * sqrt ρ := mul_nonneg hρ.1 (sqrt_nonneg _)
  exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hn.1 hr,
    mul_le_of_le_one_right hr hn.2⟩

end OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision
