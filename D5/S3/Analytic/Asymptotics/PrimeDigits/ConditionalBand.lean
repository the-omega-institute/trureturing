/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform explicit band from the Schoenfeld Chebyshev psi inequality. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitCounts
import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitMoments
import D5.S3.Analytic.Asymptotics.PrimeDigits.IntegralExpansion

open Real Set MeasureTheory intervalIntegral
noncomputable section

namespace Hyman

private theorem countError_normalized {W : ℝ} (hW : 38 ≤ W) :
    W / exp W * (20 * W * √(exp W) + 50000 * W) < (1/2) / W^2 := by
  have hp : 0 < W := by linarith
  let c := exp (-W / 2)
  have hc : 0 ≤ c := (exp_pos _).le
  have hce : c = (exp (W / 2))⁻¹ := by
    dsimp [c]
    rw [show -W / 2 = -(W / 2) by ring, Real.exp_neg]
  have hs : √(exp W) = exp (W / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have he : exp W = (exp (W / 2))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcs : c ≤ 1 / 500000 := by
    rw [hce, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (exp_half_lower hW)
  have h := fourth_mul_exp_neg_half hW
  change W^4 * c ≤ _ at h
  have h' : W^4 * c * c ≤ (1 / 50) * (1 / 500000) :=
    mul_le_mul h hcs hc (by norm_num)
  apply (lt_div_iff₀ (sq_pos_of_pos hp)).2
  calc
    _ = 20 * (W^4 * c) + 50000 * (W^4 * c * c) := by
      rw [hs, he, hce]
      field_simp
    _ < _ := by linarith

/-- A bounded weight and its first logarithmic moment give a strict normalized count estimate. -/
theorem normalizedCount {N C : ℝ} (hN : 0 < N) (hW : 38 ≤ log N)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    (hcount : |C - ∫ t in (2 : ℝ)..N, w t / log t| ≤ 20 * log N * √N + 50000 * log N) :
    |log N / N * C - (∫ u in (0 : ℝ)..1, w (N * u)) -
      (∫ u in (0 : ℝ)..1, w (N * u) * (-log u)) / log N| < 5 / (log N)^2 := by
  let W := log N
  have hNW : exp W = N := Real.exp_log hN
  have hWp : 0 < W := by linarith
  have h := normalizedIntegralExpansion hW (w := fun u ↦ w (N * u)) (hw.comp (measurable_const.mul measurable_id))
    (fun u ↦ hw₀ (N*u)) (fun u ↦ hw₁ (N*u))
  rw [hNW] at h
  have hsub (p : ℝ → ℝ) : (∫ u in (2 / N)..1, p (N * u)) = N⁻¹ * ∫ t in (2 : ℝ)..N, p t := by
    rw [integral_comp_mul_left p hN.ne', mul_one, show N * (2 / N) = 2 by field_simp, smul_eq_mul]
  rw [hsub (fun t ↦ w t / log t), ← mul_assoc, ← div_eq_mul_inv] at h
  have hh := countError_normalized hW
  rw [hNW] at hh
  have he : |W / N * (C - ∫ t in (2 : ℝ)..N, w t / log t)| < (1/2) / W^2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hWp.le hN.le)]
    exact (mul_le_mul_of_nonneg_left hcount (div_nonneg hWp.le hN.le)).trans_lt hh
  change |W / N * C - _ - _ / W| < 5 / W^2
  calc
    _ = |W / N * (C - ∫ t in (2 : ℝ)..N, w t / log t) +
      (W / N * (∫ t in (2 : ℝ)..N, w t / log t) -
        (∫ u in (0 : ℝ)..1, w (N*u)) - (∫ u in (0 : ℝ)..1, w (N*u) * (-log u)) / W)| := by
      congr 1
      ring
    _ < (1/2) / W^2 + (9/2) / W^2 := (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le he h)
    _ = _ := by rw [← add_div]; norm_num

theorem one_moments :
    (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 ∧ (∫ u in (0 : ℝ)..1, -log u) = 1 := by
  constructor
  · norm_num [intervalIntegral.integral_const]
  · rw [intervalIntegral.integral_neg, integral_log_from_zero]
    simp

theorem moment_bounds {w : ℝ → ℝ} (hm : Measurable w) (h₀ : ∀ t, 0 ≤ w t)
    (h₁ : ∀ t, w t ≤ 1) :
    (∫ u in (0 : ℝ)..1, w u) ∈ Icc (0 : ℝ) 1 ∧
    (∫ u in (0 : ℝ)..1, w u * (-log u)) ∈ Icc (0 : ℝ) 1 := by
  have hi {p : ℝ → ℝ} (hp : Measurable p) (hp' : IntervalIntegrable p volume 0 1) :
      IntervalIntegrable (fun u ↦ w u * p u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hp' ⊢
    exact hp'.norm.mono' (hm.mul hp).aestronglyMeasurable (Filter.Eventually.of_forall (fun u ↦ by
      rw [norm_mul, Real.norm_eq_abs (w u), abs_of_nonneg (h₀ u)]
      exact mul_le_of_le_one_left (norm_nonneg (p u)) (h₁ u)))
  have hw : IntervalIntegrable w volume 0 1 := by
    simpa using hi (p := fun _ ↦ 1) measurable_const intervalIntegrable_const
  have hlog (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ -log u :=
    neg_nonneg.2 (Real.log_nonpos hu.1 hu.2)
  refine ⟨⟨integral_nonneg zero_le_one (fun u _ ↦ h₀ u), ?_⟩,
    ⟨integral_nonneg zero_le_one (fun u hu ↦ mul_nonneg (h₀ u) (hlog u hu)), ?_⟩⟩
  · conv_rhs => rw [← one_moments.1]
    exact integral_mono_on zero_le_one hw intervalIntegrable_const (fun u _ ↦ h₁ u)
  · conv_rhs => rw [← one_moments.2]
    exact integral_mono_on zero_le_one
      (hi (p := fun u ↦ -log u) Real.measurable_log.neg intervalIntegrable_log'.neg)
      intervalIntegrable_log'.neg (fun u hu ↦ mul_le_of_le_one_left (hlog u hu) (h₁ u))

/-- The normalized denominator is at least one under the count error bound. -/
theorem normalized_denominator_ge_one {W Y : ℝ} (hW : 38 ≤ W)
    (hy : |Y - 1 - 1 / W| ≤ 5 / W^2) : 1 ≤ Y := by
  have hWp : 0 < W := by linarith
  have hle : 5 / W^2 ≤ 1 / W := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hWp) hWp]
    nlinarith [mul_nonneg hWp.le (show 0 ≤ W - 5 by linarith)]
  linarith [(abs_le.mp hy).1]

/-- The strict ratio remainder follows from nonstrict normalized count bounds. -/
theorem division_bound {W X Y p q : ℝ} (hW : 38 ≤ W) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hx : |X - p - q / W| ≤ 5 / W^2) (hy : |Y - 1 - 1 / W| ≤ 5 / W^2) :
    |X / Y - p - (q - p) / W| < 12 / W^2 := by
  have hWp : 0 < W := by linarith
  have hWs : 0 < W^2 := sq_pos_of_pos hWp
  let z := p + (q-p)/W
  have hdiff : |q - p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2, hq.1], by linarith [hp.1, hq.2]⟩
  have hz : |z| ≤ 1 + 1 / W := by
    have h₁ : |p| ≤ 1 := by rw [abs_of_nonneg hp.1]; exact hp.2
    have h₂ : |(q-p)/W| ≤ 1 / W := by
      rw [abs_div, abs_of_pos hWp]
      exact div_le_div_of_nonneg_right hdiff hWp.le
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hy₁ := normalized_denominator_ge_one hW hy
  have hyp : 0 < Y := by linarith
  have he : X - Y*z = (X - p - q/W) - (q-p)/W^2 - (Y - 1 - 1/W)*z := by
    dsimp [z]
    field_simp
    ring
  have hb : |X - Y*z| ≤ 5 / W^2 + 1 / W^2 + (5 / W^2) * (1 + 1 / W) := by
    rw [he]
    have h₁ : |(q-p)/W^2| ≤ 1 / W^2 := by
      rw [abs_div, abs_of_pos hWs]
      exact div_le_div_of_nonneg_right hdiff hWs.le
    have h₂ : |(Y - 1 - 1/W)*z| ≤ (5 / W^2) * (1 + 1 / W) := by
      rw [abs_mul]
      exact mul_le_mul hy hz (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx h₁)) h₂)
  have hc : |X - Y*z| < 12 / W^2 := by
    apply hb.trans_lt
    have hf : 5 / W < 1 := (div_lt_one hWp).2 (by linarith)
    calc
      _ = (11 + 5 / W) / W^2 := by ring
      _ < _ := div_lt_div_of_pos_right (by linarith) hWs
  rw [show X / Y - p - (q-p)/W = (X - Y*z)/Y by dsimp [z]; field_simp; ring,
    abs_div, abs_of_pos hyp]
  exact (div_le_self (abs_nonneg _) hy₁).trans_lt hc

/-- The strict logarithmic-scale band from the explicit Schoenfeld inequality. -/
theorem strict_band_of_psiEstimate (psiBound : PsiEstimate)
    {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    |primeLeading d N / (Nat.primeCounting ⌊N⌋₊ : ℝ) -
      P d (η N) - Φ d (η N) / (K N : ℝ)| < 15 / ((K N : ℝ) * log 10)^2 := by
  let W := log N
  let L := (K N : ℝ) * log 10
  let X := W / N * primeLeading d N
  let Y := W / N * (Nat.primeCounting ⌊N⌋₊ : ℝ)
  let p := P d (η N)
  let q := ∫ u in (0 : ℝ)..1, weight d (N * u) * (-log u)
  have hN₂ : 2 ≤ N := (by norm_num : (2 : ℝ) ≤ 10^19).trans hN
  have hNp : 0 < N := by linarith
  have hW : 38 ≤ W := by
    have h := Real.log_le_log (by positivity : 0 < (10 : ℝ)^19) hN
    rw [Real.log_pow] at h
    norm_num at h
    linarith [log_ten_bounds.1]
  have hWp : 0 < W := by linarith
  have hpq := scaled_moments hd hd' (show 1 ≤ N by linarith)
  have hz := normalizedCount hNp hW (weight_measurable d) (weight_nonneg d) (weight_le_one d)
    (leading_count_approx psiBound hd hd' hN₂ hW)
  rw [hpq.1] at hz
  have ht : |(Nat.primeCounting ⌊N⌋₊ : ℝ) - (∫ t in (2 : ℝ)..N, 1 / log t)| ≤
      20 * W * √N + 50000 * W := by
    have h := primeApprox_le psiBound (show 1 ≤ N by linarith)
    rw [li, ite_eq_left hN₂] at h
    apply h.trans
    have hb : 0 ≤ W * √N := mul_nonneg hWp.le (Real.sqrt_nonneg _)
    change 12000 + 4 * √N * W ≤ _
    nlinarith
  have hz' := normalizedCount hNp hW (w := fun _ ↦ 1) measurable_const
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) ht
  simp only [one_mul, one_moments.1, one_moments.2] at hz'
  have hb := moment_bounds (w := fun u ↦ weight d (N*u)) ((weight_measurable d).comp (measurable_const.mul measurable_id))
    (fun u ↦ weight_nonneg d (N*u)) (fun u ↦ weight_le_one d (N*u))
  rw [hpq.1] at hb
  have hdv := division_bound (X := X) (Y := Y) (p := p) (q := q) hW hb.1 hb.2 hz.le hz'.le
  have hXY : X / Y = primeLeading d N / (Nat.primeCounting ⌊N⌋₊ : ℝ) := by
    dsimp [X, Y]
    exact mul_div_mul_left _ _ (div_pos hWp hNp).ne'
  have hK : 0 < (K N : ℝ) := by
    have h := (pow_K_bounds (show 1 ≤ N by linarith)).2
    have hh : K N ≠ 0 := by
      intro he
      rw [he] at h
      norm_num at h
      exact (not_lt_of_ge ((by norm_num : (10 : ℝ) ≤ 10^19).trans hN)) h
    exact_mod_cast Nat.pos_of_ne_zero hh
  have hLp : 0 < L := mul_pos hK (by linarith [log_ten_bounds.1])
  have hη := η_bounds (show 1 ≤ N by linarith)
  have hWL : W - L = log (η N) := by
    dsimp [W, L, η]
    rw [Real.log_div hNp.ne' (by positivity), Real.log_pow]
  have hWL₀ : 0 ≤ W - L := by rw [hWL]; exact Real.log_nonneg hη.1
  have hWL₁ : W - L ≤ 3 := by
    rw [hWL]
    exact (Real.log_le_log (by linarith [hη.1]) hη.2.le).trans log_ten_bounds.2.le
  have hscale : (q - p) / L = Φ d (η N) / (K N : ℝ) := by
    change (q - p) / ((K N : ℝ) * log 10) = _
    rw [show q - p = Φ d (η N) * log 10 from hpq.2]
    field_simp [(by linarith [log_ten_bounds.1] : log 10 ≠ 0)]
  have hchange : |(q-p)/W - (q-p)/L| ≤ 3 / L^2 := by
    have he : (q-p)/W - (q-p)/L = -(q-p)*(W-L)/(W*L) := by field_simp; ring
    have hdiff : |q - p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hb.1.2, hb.2.1], by linarith [hb.1.1, hb.2.2]⟩
    rw [he, abs_div, abs_mul, abs_neg, abs_of_nonneg hWL₀, abs_of_pos (mul_pos hWp hLp)]
    calc
      _ ≤ 3 / (W * L) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hWp hLp).le
        nlinarith [mul_le_mul hdiff hWL₁ hWL₀ (by norm_num : (0 : ℝ) ≤ 1)]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hLp)
        nlinarith [mul_nonneg hWL₀ hLp.le]
  rw [← hXY, ← hscale]
  change |X / Y - p - (q-p)/L| < _
  calc
    _ = |(X/Y - p - (q-p)/W) + ((q-p)/W - (q-p)/L)| := by congr 1; ring
    _ ≤ |X/Y - p - (q-p)/W| + |(q-p)/W - (q-p)/L| := abs_add_le _ _
    _ < 12 / W^2 + 3 / L^2 := add_lt_add_of_lt_of_le hdv hchange
    _ ≤ 15 / L^2 := by
      have hle : 12 / W^2 ≤ 12 / L^2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hLp) (by
          have hWL' : L ≤ W := by linarith
          gcongr)
      calc
        _ ≤ 12 / L^2 + 3 / L^2 := add_le_add_left hle _
        _ = _ := by rw [← add_div]; norm_num

end Hyman
