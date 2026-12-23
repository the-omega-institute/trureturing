/- GID: D5/S3/Weil/ZeroData/CenteredLi/Remainder
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Remainder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parseval turns a subpolynomial counting error into a vanishing moving-tail square mean. -/

import D5.S3.Weil.ZeroData.CenteredLi.Error
import D5.S3.Weil.ZeroData.CenteredLi.Discrepancy

open Set Filter MeasureTheory
open scoped Topology BigOperators
open D5.S3.Analytic.Oscillation.OrdinateCounting

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

theorem remainder_parseval_bound (S : Spectrum) {C U : ℝ}
    (hU : 0 < U)
    (hE : ∀ t, U ≤ t → |error S t| ≤ C * t ^ (1 / 8 : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    meanNorm (remainder S U) N ≤
      2 * |error S U| / Real.sqrt (cayleyDenom U) +
        Real.sqrt (8 * Real.pi *
          (∫ t in Ioi U, error S t ^ 2 / cayleyDenom t) / N) +
        ((N - 1 : ℕ) : ℝ) * Real.sqrt (8 * Real.pi *
          (∫ t in Ioi U, error S t ^ 2 / cayleyDenom t ^ 2) / N) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((abs_nonneg (error S U)).trans (hE U le_rfl)) (Real.rpow_pos_of_pos hU _)
  let F : ℝ → ℂ := fun x => (2 : ℂ) * tailAngleDensity (discrepancyAmplitude S) U x
  let G : ℝ → ℂ := fun x => (2 : ℂ) * tailAngleDensity (phaseAmplitude S) U x
  have hEp : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ) :=
    fun t ht => hE t ht.le
  have hF2 : IntegrableOn
      (fun t => cayleyDenom t * ‖discrepancyAmplitude S t‖ ^ 2) (Ioi U) := by
    simpa only [discrepancyAmplitude_weighted_sq] using
      discrepancy_weight_integrable S hC hU hEp
  have hG2 : IntegrableOn
      (fun t => cayleyDenom t * ‖phaseAmplitude S t‖ ^ 2) (Ioi U) := by
    simpa only [phaseAmplitude_weighted_sq] using phase_weight_integrable S hC hU hEp
  have hF : MemLp F 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    convert (memLp_tailAngleDensity hU (measurable_discrepancyAmplitude S) hF2).const_smul
      (2 : ℂ) using 1 <;> funext x <;> rfl
  have hG : MemLp G 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    convert (memLp_tailAngleDensity hU (measurable_phaseAmplitude S) hG2).const_smul
      (2 : ℂ) using 1 <;> funext x <;> rfl
  have hFcoef (n : ℕ) : angleCoefficient F n =
      2 * ∫ t in Ioi U, discrepancyAmplitude S t * q t ^ n := by
    rw [angleCoefficient_eq_integral]
    simp only [F, mul_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_tailAngleDensity hU]
  have hGcoef (n : ℕ) : angleCoefficient G n =
      2 * ∫ t in Ioi U, phaseAmplitude S t * q t ^ n := by
    rw [angleCoefficient_eq_integral]
    simp only [G, mul_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_tailAngleDensity hU]
  have hFenergy : (∫ x in -Real.pi..Real.pi, ‖F x‖ ^ 2) =
      4 * ∫ t in Ioi U, error S t ^ 2 / cayleyDenom t := by
    have hp (x : ℝ) : ‖F x‖ ^ 2 =
        4 * ‖tailAngleDensity (discrepancyAmplitude S) U x‖ ^ 2 := by
      norm_num [F, norm_mul, mul_pow]
    simp_rw [hp]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sq_tailAngleDensity hU]
    simp_rw [discrepancyAmplitude_weighted_sq]
  have hGenergy : (∫ x in -Real.pi..Real.pi, ‖G x‖ ^ 2) =
      4 * ∫ t in Ioi U, error S t ^ 2 / cayleyDenom t ^ 2 := by
    have hp (x : ℝ) : ‖G x‖ ^ 2 =
        4 * ‖tailAngleDensity (phaseAmplitude S) U x‖ ^ 2 := by
      norm_num [G, norm_mul, mul_pow]
    simp_rw [hp]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sq_tailAngleDensity hU]
    simp_rw [phaseAmplitude_weighted_sq]
  have hboundary (n : ℕ) (_ : n < N) :
      |-error S U * kernel n U| ≤ 2 * |error S U| / Real.sqrt (cayleyDenom U) := by
    rw [abs_mul, abs_neg]
    calc
      |error S U| * |kernel n U| ≤ |error S U| *
          (2 / Real.sqrt (cayleyDenom U)) :=
        mul_le_mul_of_nonneg_left (abs_kernel_le n U) (abs_nonneg _)
      _ = _ := by ring
  have hdecomp (n : ℕ) (_ : n < N) : remainder S U n =
      -error S U * kernel n U - (angleCoefficient F n).re -
        (n : ℝ) * (angleCoefficient G n).re := by
    rw [hFcoef, hGcoef]
    have hh := remainder_eq_two_integrals S n
      (discrepancy_amplitude_integrable S hC hU hEp n)
      (phase_amplitude_integrable S hC hU hEp n)
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, mul_assoc, mul_left_comm] using hh
  have h := differentiated_angle_parseval hF hG hN hboundary hdecomp
  rw [hFenergy, hGenergy] at h
  have hnorm : Real.sqrt
      ((∑ n ∈ Finset.range N, remainder S U n ^ 2) / (N : ℝ)) =
      meanNorm (remainder S U) N := by
    rw [show ((∑ n ∈ Finset.range N, remainder S U n ^ 2) / (N : ℝ)) =
      meanSquare (remainder S U) N by rfl, ← meanNorm_sq,
      Real.sqrt_sq (meanNorm_nonneg _ _)]
  rw [hnorm] at h
  have hscale (x : ℝ) : 2 * Real.pi * (4 * x) = 8 * Real.pi * x := by ring
  simpa only [hscale] using h

theorem remainder_meanSquare_power_bound (S : Spectrum) {C U : ℝ}
    (hU : 0 < U)
    (hE : ∀ t, U ≤ t → |error S t| ≤ C * t ^ (1 / 8 : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    meanSquare (remainder S U) N ≤
      12 * C ^ 2 * U ^ (-7 / 4 : ℝ) +
        32 * Real.pi * C ^ 2 * U ^ (-3 / 4 : ℝ) / N +
        (96 * Real.pi * C ^ 2 / 11) * N * U ^ (-11 / 4 : ℝ) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((abs_nonneg (error S U)).trans (hE U le_rfl)) (Real.rpow_pos_of_pos hU _)
  let IF : ℝ := ∫ t in Ioi U, error S t ^ 2 / cayleyDenom t
  let IG : ℝ := ∫ t in Ioi U, error S t ^ 2 / cayleyDenom t ^ 2
  let B : ℝ := 2 * |error S U| / Real.sqrt (cayleyDenom U)
  let A : ℝ := 8 * Real.pi * IF / N
  let G : ℝ := 8 * Real.pi * IG / N
  let k : ℝ := ((N - 1 : ℕ) : ℝ)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hIF : 0 ≤ IF := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (cayleyDenom_pos _).le
  have hIG : 0 ≤ IG := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hkN : k ≤ (N : ℝ) := by
    dsimp [k]
    exact_mod_cast Nat.sub_le N 1
  have hp := remainder_parseval_bound S hU hE hN
  change meanNorm (remainder S U) N ≤ B + Real.sqrt A + k * Real.sqrt G at hp
  have hsq : meanSquare (remainder S U) N ≤ 3 * B ^ 2 + 3 * A + 3 * k ^ 2 * G := by
    rw [← meanNorm_sq]
    have hp2 := pow_le_pow_left₀ (meanNorm_nonneg (remainder S U) N) hp 2
    have ha := Real.sq_sqrt hA
    have hg := Real.sq_sqrt hG
    have hkg := congrArg (fun x : ℝ => k ^ 2 * x) hg
    nlinarith only [hp2, ha, hkg, sq_nonneg (B - Real.sqrt A),
      sq_nonneg (B - k * Real.sqrt G), sq_nonneg (Real.sqrt A - k * Real.sqrt G)]
  have hB2 : B ^ 2 ≤ 4 * C ^ 2 * U ^ (-7 / 4 : ℝ) := by
    have hb := discrepancy_weight_power_bound S hC hU (hE U le_rfl)
    have hBid : B ^ 2 = 4 * (error S U ^ 2 / cayleyDenom U) := by
      dsimp [B]
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (cayleyDenom_pos U).le]
      ring
    rw [hBid]
    nlinarith only [hb]
  have hEp : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ) :=
    fun t ht => hE t ht.le
  have hIFbound := discrepancy_weight_integral_bound S hC hU hEp
  have hIGbound := phase_weight_integral_bound S hC hU hEp
  change IF ≤ (4 * C ^ 2 / 3) * U ^ (-3 / 4 : ℝ) at hIFbound
  change IG ≤ (4 * C ^ 2 / 11) * U ^ (-11 / 4 : ℝ) at hIGbound
  have hAbound : 3 * A ≤ 32 * Real.pi * C ^ 2 * U ^ (-3 / 4 : ℝ) / N := by
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hIFbound (show 0 ≤ 24 * Real.pi by positivity)) hNp.le
    dsimp [A]
    convert hh using 1 <;> ring
  have hGbound : 3 * k ^ 2 * G ≤
      (96 * Real.pi * C ^ 2 / 11) * N * U ^ (-11 / 4 : ℝ) := by
    have hk2 := pow_le_pow_left₀ hk hkN 2
    calc
      3 * k ^ 2 * G ≤ 3 * (N : ℝ) ^ 2 * G := by gcongr
      _ = 24 * Real.pi * (N : ℝ) * IG := by
        dsimp [G]
        field_simp [hNp.ne'] <;> ring
      _ ≤ 24 * Real.pi * (N : ℝ) *
          ((4 * C ^ 2 / 11) * U ^ (-11 / 4 : ℝ)) := by gcongr
      _ = _ := by ring
  nlinarith only [hsq, hB2, hAbound, hGbound]

theorem remainder_meanSquare_sqrt_bound (S : Spectrum) {C : ℝ}
    {N : ℕ} (hN : 1 ≤ N)
    (hE : ∀ t, Real.sqrt (N : ℝ) ≤ t → |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    meanSquare (remainder S (Real.sqrt (N : ℝ))) N ≤
      (12 * C ^ 2 + 32 * Real.pi * C ^ 2 + 96 * Real.pi * C ^ 2 / 11) *
        (N : ℝ) ^ (-3 / 8 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hU : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNp
  have hp := remainder_meanSquare_power_bound S hU hE hN
  have hu (r : ℝ) : (Real.sqrt (N : ℝ)) ^ r = (N : ℝ) ^ (r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
    congr 1
    ring
  rw [hu, hu, hu] at hp
  norm_num at hp
  have hdiv : (N : ℝ) ^ (-3 / 8 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-11 / 8 : ℝ) := by
    rw [← Real.rpow_sub_one hNp.ne']
    norm_num
  have hmul : (N : ℝ) * (N : ℝ) ^ (-11 / 8 : ℝ) =
      (N : ℝ) ^ (-3 / 8 : ℝ) := by
    calc
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-11 / 8 : ℝ) := by
        rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + (-11 / 8 : ℝ)) := (Real.rpow_add hNp _ _).symm
      _ = _ := by norm_num
  have htermF : 32 * Real.pi * C ^ 2 * (N : ℝ) ^ (-3 / 8 : ℝ) / (N : ℝ) =
      32 * Real.pi * C ^ 2 * (N : ℝ) ^ (-11 / 8 : ℝ) := by
    rw [mul_div_assoc, hdiv]
  have htermG : (96 * Real.pi * C ^ 2 / 11) * (N : ℝ) *
      (N : ℝ) ^ (-11 / 8 : ℝ) =
      (96 * Real.pi * C ^ 2 / 11) * (N : ℝ) ^ (-3 / 8 : ℝ) := by
    rw [mul_assoc, hmul]
  simp only [neg_div] at htermF htermG
  rw [htermF, htermG] at hp
  have h1 : (N : ℝ) ^ (-7 / 8 : ℝ) ≤ (N : ℝ) ^ (-3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h2 : (N : ℝ) ^ (-11 / 8 : ℝ) ≤ (N : ℝ) ^ (-3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  simp only [neg_div] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * C ^ 2 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 32 * Real.pi * C ^ 2 by positivity)]

/-- A subpolynomial cumulative counting error gives a vanishing actual strict tail. -/
theorem tendsto_remainder_meanNorm_sqrt_of_power (S : Spectrum) {C : ℝ}
    (hE : ∀ᶠ t : ℝ in atTop, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    Tendsto (fun N : ℕ => meanNorm (remainder S (Real.sqrt (N : ℝ))) N) atTop (nhds 0) := by
  obtain ⟨U0, hU0⟩ := eventually_atTop.mp hE
  let K : ℝ := 12 * C ^ 2 + 32 * Real.pi * C ^ 2 + 96 * Real.pi * C ^ 2 / 11
  have hcut : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ N : ℕ in atTop,
      meanSquare (remainder S (Real.sqrt (N : ℝ))) N ≤ K * (N : ℝ) ^ (-3 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hcut.eventually_ge_atTop U0] with N hN hNU
    exact remainder_meanSquare_sqrt_bound S hN (fun t ht => hU0 t (hNU.trans ht))
  have hmajor : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-3 / 8 : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul K
  have hsq : Tendsto (fun N : ℕ => meanSquare (remainder S (Real.sqrt (N : ℝ))) N)
      atTop (nhds 0) := by
    apply squeeze_zero' _ hbound hmajor
    exact Filter.Eventually.of_forall (fun N => by rw [← meanNorm_sq]; positivity)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  convert h using 1
  · funext N
    change meanNorm (remainder S (Real.sqrt (N : ℝ))) N =
      Real.sqrt (meanSquare (remainder S (Real.sqrt (N : ℝ))) N)
    rw [← meanNorm_sq, Real.sqrt_sq (meanNorm_nonneg _ _)]
  · simp

end D5.S3.Weil.ZeroData.CenteredLi
