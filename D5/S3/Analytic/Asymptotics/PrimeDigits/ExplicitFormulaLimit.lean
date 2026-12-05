/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/ExplicitFormulaLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/ExplicitFormulaLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-order inclusive decimal prime digit limit from the integrated explicit formula. -/
import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitCounts
import D5.S3.Analytic.Asymptotics.PrimeDigits.IntegralExpansion
import D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments
import D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts.PrimeCountingSecants

open Set Finset MeasureTheory intervalIntegral Real Filter Asymptotics
open scoped Topology

namespace Hyman

open D5.S3.Weil.Mertens.IntegratedExplicit
open private prime_count_endpoint from D5.S3.Analytic.Asymptotics.PrimeDigits.PrimeApprox
open private primeLeading_strict leading_endpoint clipped_integral
  from D5.S3.Analytic.Asymptotics.PrimeDigits.DigitCounts

noncomputable section

private abbrev primeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private theorem prime_errors :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |primeCount x - li x| ≤ C * x ^ (3 / 4 : ℝ) ∧
      |primesLT x - li x| ≤ C * x ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := primeCounting_sub_logIntegral_bound
  refine ⟨C + 1, by positivity, ?_⟩
  intro x hx
  have hp : 1 ≤ x ^ (3 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hx (by norm_num : (0 : ℝ) ≤ 3/4)
  have he : |primeCount x - li x| ≤ C * x ^ (3 / 4 : ℝ) := by
    by_cases h : 2 ≤ x
    · simpa [li, h] using hb x h
    · have hfloor : ⌊x⌋₊ < 2 := (Nat.floor_lt (by linarith)).2 (by exact_mod_cast lt_of_not_ge h)
      have hπ := Nat.primeCounting_eq_zero_iff.mpr (by omega : ⌊x⌋₊ ≤ 1)
      simp [primeCount, hπ, li, h]
      positivity
  constructor
  · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · calc
      _ = |(primesLT x - primeCount x) + (primeCount x - li x)| := by ring_nf
      _ ≤ |primesLT x - primeCount x| + |primeCount x - li x| := abs_add_le _ _
      _ ≤ 1 + C * x ^ (3 / 4 : ℝ) := add_le_add prime_count_endpoint he
      _ ≤ _ := by rw [add_mul, one_mul]; linarith

private theorem digit_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
      ∀ T : ℝ, 2 ≤ T →
      |primeLeading d T - (∫ t in (2 : ℝ)..T, weight d t / log t)| ≤
        C * ((K T : ℝ) + 1) * T ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, herror⟩ := prime_errors
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro d hd hd' T hT
  have h₁ : 1 ≤ T := by linarith
  let E := fun x : ℝ => primesLT x - li x
  let w : ℕ → Prop := fun p => p.Prime ∧ (p : ℝ) ∈ digitSet d
  let : DecidablePred w := Classical.decPred w
  let v : ℝ := Nat.count w ⌈T⌉₊
  have hsum : primeLeading d T - (∫ t in (2 : ℝ)..T, weight d t / log t) =
      (primeLeading d T - v) +
        ∑ j ∈ range (K T + 1), (E (high d j T) - E (low d j)) := by
    rw [clipped_integral hd hd' hT]
    have hv : v = ∑ j ∈ range (K T + 1), (primesLT (high d j T) - primesLT (low d j)) :=
      primeLeading_strict hd hd' h₁
    unfold E
    simp only [Finset.sum_sub_distrib] at hv ⊢
    rw [hv]
    ring
  have hterm (j : ℕ) : |E (high d j T) - E (low d j)| ≤ 2 * C * T ^ (3 / 4 : ℝ) := by
    have hlo : 1 ≤ low d j := by
      unfold low
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (one_le_pow₀ (by norm_num))
    by_cases hj : low d j ≤ T
    · have hhi : high d j T ≤ T := max_le hj (min_le_left _ _)
      have hbound {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ T) : |E x| ≤ C * T ^ (3 / 4 : ℝ) :=
        ((herror x hx).2).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hx' (by norm_num)) hC)
      calc
        _ ≤ |E (high d j T)| + |E (low d j)| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E (high d j T)) (-E (low d j))
        _ ≤ _ := by
          have hb := hbound (x := high d j T) (hlo.trans (le_max_left _ _)) hhi
          have ha := hbound hlo hj
          linarith only [hb, ha]
    · have hhigh : high d j T = low d j :=
        max_eq_left ((min_le_left _ _).trans (le_of_not_ge hj))
      rw [hhigh, sub_self, abs_zero]
      positivity
  have hsum_bound : (∑ j ∈ range (K T + 1), |E (high d j T) - E (low d j)|) ≤
      ((K T : ℝ) + 1) * (2 * C * T ^ (3 / 4 : ℝ)) := by
    calc
      _ ≤ ∑ _j ∈ range (K T + 1), 2 * C * T ^ (3 / 4 : ℝ) :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by simp
  have hend : |primeLeading d T - v| ≤ 1 := leading_endpoint
  have hscale : 1 ≤ ((K T : ℝ) + 1) * T ^ (3 / 4 : ℝ) := by
    apply one_le_mul_of_one_le_of_one_le (by simp)
    simpa using Real.rpow_le_rpow zero_le_one h₁ (by norm_num : (0 : ℝ) ≤ 3/4)
  rw [hsum]
  calc
    _ ≤ 1 + ∑ j ∈ range (K T + 1), |E (high d j T) - E (low d j)| :=
      (abs_add_le _ _).trans (add_le_add hend (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by nlinarith only [hsum_bound, hscale]

private theorem weight_scale (d : ℕ) (k : ℕ) (t : ℝ) :
    weight d ((10 : ℝ)^k * t) = weight d t := by
  have h := digitSet_scale_iff d (k : ℤ) t
  rw [zpow_natCast] at h
  by_cases ht : t ∈ digitSet d <;> simp [weight, h, ht]

private theorem weighted_integrable {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (weight d t - 1 / 9) * f t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  refine hf.norm.mono' (((weight_measurable d).sub measurable_const).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs (weight d t - 1 / 9)]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [weight_nonneg d t],
    by linarith [weight_le_one d t]⟩)

private theorem normalized_centered_moments {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    (∫ t in (0 : ℝ)..1, weight d t - 1 / 9) = 0 ∧
    (∫ t in (0 : ℝ)..1, (weight d t - 1 / 9) * log t) = centeredLogCoefficient d := by
  let f : ℝ → ℝ := fun t => weight d t - 1 / 9
  obtain ⟨hmass, hmoment⟩ := centered_complete_decade_log_moment hd hd' 1
  norm_num only [pow_one] at hmass hmoment
  rw [integral_Ico_eq_integral_Ioc, ← integral_of_le (by norm_num : (1 : ℝ) ≤ 10)] at hmass hmoment
  change (∫ t in (1 : ℝ)..10, f t) = 0 at hmass
  change (∫ t in (1 : ℝ)..10, f t * log t) = 9 * centeredLogCoefficient d at hmoment
  have hf {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    simpa [f] using weighted_integrable (d := d) (f := fun _ => 1) hab intervalIntegrable_const
  have hi {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable (fun t => f t * log t) volume a b :=
    weighted_integrable hab intervalIntegrable_log'
  have hs (t : ℝ) : f (10 * t) = f t := by simpa [f] using weight_scale d 1 t
  have hm := integral_comp_mul_left f (a := 0) (b := 1) (c := 10) (by norm_num)
  simp only [hs, mul_zero, mul_one, smul_eq_mul] at hm
  have hsplit := integral_add_adjacent_intervals (hf zero_le_one) (hf (by norm_num : (1 : ℝ) ≤ 10))
  rw [hmass, add_zero] at hsplit
  have hzero : (∫ t in (0 : ℝ)..1, f t) = 0 := by rw [← hsplit] at hm; linarith
  refine ⟨hzero, ?_⟩
  have hscale := integral_comp_mul_left (fun t => f t * log t) (a := 0) (b := 1) (c := 10)
    (by norm_num)
  simp only [hs, mul_zero, mul_one, smul_eq_mul] at hscale
  have hshift : (∫ t in (0 : ℝ)..1, f t * log (10 * t)) =
      ∫ t in (0 : ℝ)..1, f t * log t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, log 10 * f t + f t * log t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.log_mul (by norm_num) ht.1.ne']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hf zero_le_one).const_mul _) (hi zero_le_one),
          intervalIntegral.integral_const_mul, hzero, mul_zero, zero_add]
  rw [hshift] at hscale
  have hsplit' := integral_add_adjacent_intervals (hi zero_le_one) (hi (by norm_num : (1 : ℝ) ≤ 10))
  rw [hmoment] at hsplit'
  linarith

private theorem expanded_integral {T : ℝ} (hT : 0 < T) (hW : 38 ≤ log T)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1) :
    |log T / T * (∫ t in (2 : ℝ)..T, w t / log t) -
      (∫ u in (0 : ℝ)..1, w (T * u)) -
      (∫ u in (0 : ℝ)..1, w (T * u) * (-log u)) / log T| ≤ (9 / 2) / (log T)^2 := by
  have h := normalizedIntegralExpansion hW (w := fun u ↦ w (T * u))
    (hw.comp (measurable_const.mul measurable_id)) (fun u ↦ hw₀ _) (fun u ↦ hw₁ _)
  rw [Real.exp_log hT] at h
  have hsub (p : ℝ → ℝ) : (∫ u in (2 / T)..1, p (T * u)) =
      T⁻¹ * ∫ t in (2 : ℝ)..T, p t := by
    rw [integral_comp_mul_left p hT.ne', mul_one, show T * (2 / T) = 2 by field_simp,
      smul_eq_mul]
  rw [hsub (fun t ↦ w t / log t), ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

private def decade (k : ℕ) : ℝ := (10 : ℝ)^k

private def decadeLog (k : ℕ) : ℝ := log (decade k)

private theorem decade_pos (k : ℕ) : 0 < decade k := by unfold decade; positivity

private theorem log_decade (k : ℕ) : decadeLog k = (k : ℝ) * log 10 := by
  simp [decadeLog, decade, Real.log_pow]

private theorem log_decade_atTop : Tendsto decadeLog atTop atTop := by
  simp only [funext log_decade]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))

private theorem K_decade (k : ℕ) : K (decade k) = k := by
  simp [K, decade, Real.logb_pow]

private theorem count_remainder_limit (n : ℕ) :
    Tendsto (fun k : ℕ => decadeLog k ^ n * exp (-decadeLog k / 4)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)).comp log_decade_atTop
  simpa only [Function.comp_def, Real.rpow_natCast, neg_mul, mul_comm (1 / 4 : ℝ),
    mul_one_div, neg_div] using h

private theorem inverse_decade_log : Tendsto (fun k => (decadeLog k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp log_decade_atTop

private theorem rpow_div_decade (k : ℕ) :
    decade k ^ (3 / 4 : ℝ) / decade k = exp (-decadeLog k / 4) := by
  unfold decadeLog
  rw [Real.rpow_def_of_pos (decade_pos k), ← Real.exp_log (decade_pos k), ← exp_sub]
  simp only [Real.log_exp]
  congr 1
  ring

private theorem exp_remainder_bound {k : ℕ} (hk : 38 ≤ decadeLog k) :
    ((k : ℝ) + 1) ≤ 2 * decadeLog k := by
  have h := mul_le_mul_of_nonneg_left log_ten_bounds.1.le (Nat.cast_nonneg k)
  rw [log_decade] at hk ⊢
  linarith

private theorem normalized_count_remainder {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 38 ≤ decadeLog k)
    {count integral : ℝ}
    (herr : |count - integral| ≤ C * ((k : ℝ) + 1) * decade k ^ (3 / 4 : ℝ)) :
    |decadeLog k * (decadeLog k / decade k * count -
      decadeLog k / decade k * integral)| ≤ 2 * C * (decadeLog k ^ 3 * exp (-decadeLog k / 4)) := by
  let W := decadeLog k
  let T := decade k
  have hp : 0 ≤ W ^ 2 / T := by dsimp [T]; positivity [decade_pos k]
  have hw : 0 ≤ W := by dsimp [W]; linarith
  rw [show W * (W / T * count - W / T * integral) = W ^ 2 / T * (count - integral) by ring,
    abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ W ^ 2 / T * (C * ((k : ℝ) + 1) * T ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left herr hp
    _ = C * (W ^ 2 * ((k : ℝ) + 1)) * exp (-W / 4) := by
      rw [← rpow_div_decade]
      change _ = C * (W ^ 2 * ((k : ℝ) + 1)) * (T ^ (3 / 4 : ℝ) / T)
      ring
    _ ≤ _ := by
      have hb : ((k : ℝ) + 1) ≤ 2 * W := exp_remainder_bound hk
      have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg W)
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hC)
        (Real.exp_nonneg (-W / 4))
      simpa only [show W ^ 2 * (2 * W) = 2 * W ^ 3 by ring,
        show C * (2 * W ^ 3) * exp (-W / 4) = 2 * C * (W ^ 3 * exp (-W / 4)) by ring]
        using hh

private theorem logarithmic_moments {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    (∫ u in (0 : ℝ)..1, weight d u) = 1 / 9 ∧
    (∫ u in (0 : ℝ)..1, weight d u * (-log u)) = 1 / 9 - centeredLogCoefficient d := by
  obtain ⟨hm, hl⟩ := normalized_centered_moments hd hd'
  have hi {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
      IntervalIntegrable (fun t => weight d t * f t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf ⊢
    refine hf.norm.mono' ((weight_measurable d).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs (weight d t), abs_of_nonneg (weight_nonneg d t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one d t)
  have hi₁ : IntervalIntegrable (weight d) volume 0 1 := by
    simpa only [mul_one] using hi (f := fun _ => 1) intervalIntegrable_const
  rw [intervalIntegral.integral_sub hi₁ intervalIntegrable_const] at hm
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hm
  refine ⟨by linarith, ?_⟩
  simp only [sub_mul] at hl
  rw [intervalIntegral.integral_sub (hi intervalIntegrable_log')
    (intervalIntegrable_log'.const_mul _), intervalIntegral.integral_const_mul, integral_log] at hl
  simp only [Real.log_one, Real.log_zero, mul_zero, sub_zero, zero_sub] at hl
  simp only [mul_neg, intervalIntegral.integral_neg]
  linarith

private theorem moment_expansion_at_decade {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    {k : ℕ} (hk : 38 ≤ decadeLog k) :
    |decadeLog k / decade k * (∫ t in (2 : ℝ)..decade k, weight d t / log t) -
      1 / 9 - (1 / 9 - centeredLogCoefficient d) / decadeLog k| ≤
        (9 / 2) / decadeLog k ^ 2 := by
  have h := expanded_integral (decade_pos k) hk (weight_measurable d)
    (weight_nonneg d) (weight_le_one d)
  simp_rw [show ∀ t, weight d (decade k * t) = weight d t from weight_scale d k] at h
  rw [(logarithmic_moments hd hd').1, (logarithmic_moments hd hd').2] at h
  exact h

private theorem total_expansion_at_decade {k : ℕ} (hk : 38 ≤ decadeLog k) :
    |decadeLog k / decade k * (∫ t in (2 : ℝ)..decade k, 1 / log t) -
      1 - 1 / decadeLog k| ≤ (9 / 2) / decadeLog k ^ 2 := by
  have h := expanded_integral (decade_pos k) hk (w := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simpa [decadeLog, intervalIntegral.integral_neg, integral_log] using h

private theorem tends_to_normalized_count {C mass moment : ℝ} (hC : 0 ≤ C)
    {count integral : ℕ → ℝ}
    (hcount : ∀ᶠ k in atTop, |count k - integral k| ≤
      C * ((k : ℝ) + 1) * decade k ^ (3 / 4 : ℝ))
    (hexpand : ∀ᶠ k in atTop,
      |decadeLog k / decade k * integral k - mass - moment / decadeLog k| ≤
        (9 / 2) / decadeLog k ^ 2) :
    Tendsto (fun k => decadeLog k * (decadeLog k / decade k * count k - mass))
      atTop (𝓝 moment) := by
  have hlim : Tendsto (fun k => 2 * C * (decadeLog k ^ 3 * exp (-decadeLog k / 4)) +
      (9 / 2) / decadeLog k) atTop (𝓝 0) := by
    have h := ((count_remainder_limit 3).const_mul (2 * C)).add
      (inverse_decade_log.const_mul (9 / 2 : ℝ))
    rw [mul_zero, mul_zero, add_zero] at h
    exact h.congr fun k => by rw [div_eq_mul_inv (9 / 2 : ℝ)]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hlim)
  filter_upwards [tendsto_atTop.1 log_decade_atTop 38, hcount, hexpand] with k hk hcount' hexpand'
  let W := decadeLog k
  let T := decade k
  have hw : 0 < W := by dsimp [W]; linarith
  have hfirst := normalized_count_remainder hC hk hcount'
  change |W / T * integral k - mass - moment / W| ≤ (9 / 2) / W ^ 2 at hexpand'
  have hsecond : |W * (W / T * integral k - mass) - moment| ≤ (9 / 2) / W := by
    have hmul := mul_le_mul_of_nonneg_left hexpand' hw.le
    nth_rw 1 [← abs_of_pos hw] at hmul
    rw [← abs_mul] at hmul
    convert hmul using 2
    · field_simp
    · field_simp
  simp only [Real.norm_eq_abs, abs_abs]
  calc
    _ = |W * (W / T * count k - W / T * integral k) +
        (W * (W / T * integral k - mass) - moment)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfirst hsecond)

private theorem normalized_terminal {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Tendsto (fun k => decadeLog k / decade k * primeCount (decade k)) atTop (𝓝 1) ∧
    Tendsto (fun k => decadeLog k ^ 2 / decade k *
      (primeLeading d (decade k) - primeCount (decade k) / 9)) atTop
      (𝓝 (-centeredLogCoefficient d)) := by
  obtain ⟨Cp, hCp, hp⟩ := prime_errors
  obtain ⟨Cd, hCd, hdigit⟩ := digit_error
  have hlarge := tendsto_atTop.1 log_decade_atTop 38
  have hT : ∀ᶠ k in atTop, 2 ≤ decade k :=
    tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)) 2
  have htotal : Tendsto (fun k => decadeLog k * (decadeLog k / decade k *
      primeCount (decade k) - 1)) atTop (𝓝 1) := by
    refine tends_to_normalized_count hCp
      (integral := fun k => ∫ t in (2 : ℝ)..decade k, 1 / log t) ?_ ?_
    · filter_upwards [hT] with k hk
      have hb := (hp (decade k) (by linarith)).1
      rw [li, ite_eq_left hk] at hb
      apply hb.trans
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCp (by simp))
        (Real.rpow_nonneg (decade_pos k).le _)
    · exact hlarge.mono fun k hk => total_expansion_at_decade hk
  have hleading : Tendsto (fun k => decadeLog k * (decadeLog k / decade k *
      primeLeading d (decade k) - 1 / 9)) atTop (𝓝 (1 / 9 - centeredLogCoefficient d)) := by
    refine tends_to_normalized_count hCd
      (integral := fun k => ∫ t in (2 : ℝ)..decade k, weight d t / log t) ?_ ?_
    · filter_upwards [hT] with k hk
      simpa only [K_decade] using hdigit d hd hd' (decade k) hk
    · exact hlarge.mono fun k hk => moment_expansion_at_decade hd hd' hk
  constructor
  · have h := (htotal.mul inverse_decade_log).add_const 1
    rw [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [hlarge] with k hk
    have hw : decadeLog k ≠ 0 := by linarith
    field_simp
    ring
  · have h := hleading.sub (htotal.div_const 9)
    rw [show 1 / 9 - centeredLogCoefficient d - 1 / 9 = -centeredLogCoefficient d by ring] at h
    apply h.congr
    intro k
    ring

/-- Along inclusive complete-decade cutoffs, every digit has the reciprocal-log coefficient. -/
theorem primeLeading_complete_decade_limit :
    let count := fun p : ℕ × ℝ => primeLeading p.1 p.2
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 →
    Tendsto (fun k : ℕ => (k : ℝ) *
      (count (d, (10 : ℝ)^k) / (Nat.primeCounting ⌊(10 : ℝ)^k⌋₊ : ℝ) - 1 / 9))
      atTop (𝓝 (-centeredLogCoefficient d / log 10)) := by
  intro _count d hd hd'
  change Tendsto (fun k : ℕ => (k : ℝ) *
    (primeLeading d ((10 : ℝ)^k) / (Nat.primeCounting ⌊(10 : ℝ)^k⌋₊ : ℝ) - 1 / 9))
    atTop (𝓝 (-centeredLogCoefficient d / log 10))
  obtain ⟨hp, hdigit⟩ := normalized_terminal hd hd'
  have hlog := (Real.log_pos (show (1 : ℝ) < 10 by norm_num)).ne'
  have h := (hdigit.div hp one_ne_zero).div_const (log 10)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hT : 2 ≤ decade k := by
    unfold decade
    exact (by norm_num : (2 : ℝ) ≤ 10 ^ (1 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) hk)
  have hπ : (primeCount (decade k)) ≠ 0 := by
    have hfloor : 2 ≤ ⌊decade k⌋₊ :=
      (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hT)
    exact Nat.cast_ne_zero.mpr (fun he => by
      have := Nat.primeCounting_eq_zero_iff.mp he
      omega)
  have hw : decadeLog k ≠ 0 := by
    change log (decade k) ≠ 0
    exact (Real.log_pos (by linarith)).ne'
  have ht := (decade_pos k).ne'
  change (_ / _ / log 10 : ℝ) = (k : ℝ) * (_ / primeCount (decade k) - 1 / 9)
  change _ = (k : ℝ) * (primeLeading d (decade k) / primeCount (decade k) - 1 / 9)
  field_simp
  rw [log_decade]
  ring

end
end Hyman
