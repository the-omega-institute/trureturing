/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform strict prime-prefix rate and nonzero first-order decade coefficient. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.DecimalPrefixMoments
import D5.S3.Analytic.Asymptotics.PrimeDigits.IntegralExpansion
import D5.S3.Zeros.GRH
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld
import Mathlib.Data.Nat.Factorization.Defs

/-! # Uniform strict prime-prefix rate and nonzero first-order decade coefficient -/

open Real Set MeasureTheory intervalIntegral
noncomputable section

namespace Hyman.DecimalBlock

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

private theorem normalizedCount {N C : ℝ} (hN : 0 < N) (hW : 38 ≤ log N)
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

private theorem one_moments :
    (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 ∧ (∫ u in (0 : ℝ)..1, -log u) = 1 := by
  constructor
  · norm_num [intervalIntegral.integral_const]
  · rw [intervalIntegral.integral_neg, integral_log_from_zero]
    simp

private theorem division_bound {W X Y p q : ℝ} (hW : 38 ≤ W) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hx : |X - p - q / W| < 5 / W^2) (hy : |Y - 1 - 1 / W| < 5 / W^2) :
    1 ≤ Y ∧ |X / Y - p - (q - p) / W| < 12 / W^2 := by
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
  have hy₁ : 1 ≤ Y := by
    have hh := (abs_le.mp hy.le).1
    have hle : 5 / W^2 ≤ 1 / W := by
      rw [div_le_div_iff₀ hWs hWp]
      nlinarith [mul_nonneg hWp.le (show 0 ≤ W - 5 by linarith)]
    linarith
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
      exact mul_le_mul hy.le hz (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx.le h₁)) h₂)
  have hc : |X - Y*z| < 12 / W^2 := by
    apply hb.trans_lt
    have hf : 5 / W < 1 := (div_lt_one hWp).2 (by linarith)
    calc
      _ = (11 + 5 / W) / W^2 := by ring
      _ < _ := div_lt_div_of_pos_right (by linarith) hWs
  refine ⟨hy₁, ?_⟩
  rw [show X / Y - p - (q-p)/W = (X - Y*z)/Y by dsimp [z]; field_simp; ring,
    abs_div, abs_of_pos hyp]
  exact (div_le_self (abs_nonneg _) hy₁).trans_lt hc

/-- The coefficient of the inverse decade index in the prefix ratio. -/
def prefixCoefficient (b : DecimalBlock) (s : ℝ) : ℝ :=
  b.centeredMoment s / log 10

private theorem log_cutoff_lower {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) : 38 ≤ log N := by
  have h := Real.log_le_log (by positivity : 0 < (10 : ℝ)^19) hN
  rw [Real.log_pow] at h
  norm_num at h
  linarith [log_ten_bounds.1]

private theorem decade_pos {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) : 0 < (K N : ℝ) := by
  have h10 := (by norm_num : (10 : ℝ) ≤ 10^19).trans hN
  have hu := (pow_K_bounds ((by norm_num : (1 : ℝ) ≤ 10).trans h10)).2
  have hk : K N ≠ 0 := by
    intro hz
    rw [hz, zero_add, pow_one] at hu
    exact (not_lt_of_ge h10) hu
  exact_mod_cast Nat.pos_of_ne_zero hk

private theorem log_cutoff_decomposition {N : ℝ} (hN : 1 ≤ N) :
    log N - (K N : ℝ) * log 10 = log (η N) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  unfold η
  rw [Real.log_div hNp.ne' (by positivity), Real.log_pow]

/-- The strict comparison between the two certified remainder scales. -/
private theorem decade_error_comparison {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    15 / ((K N : ℝ) * log 10)^2 < 3 / (K N : ℝ)^2 := by
  have hK := decade_pos hN
  have hlog : 23 / 10 < log 10 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hconstant : 15 < 3 * (log 10)^2 := by
    nlinarith [sq_nonneg (log 10 - 23 / 10)]
  rw [mul_pow, div_lt_div_iff₀
    (mul_pos (sq_pos_of_pos hK) (sq_pos_of_pos (by linarith : 0 < log 10)))
    (sq_pos_of_pos hK)]
  nlinarith only [mul_lt_mul_of_pos_left hconstant (sq_pos_of_pos hK)]

-- The frozen RH theorem supplies the pointwise Schoenfeld estimate used by the
-- strict and inclusive prime approximations.
private theorem schoenfeld_psi : PsiEstimate := fun _ hx ↦
  ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le
    riemannHypothesis hx

private theorem numerator_error (b : DecimalBlock) {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    |b.primeCount N - (∫ t in (2 : ℝ)..N, weight b.value t / log t)| ≤
      20 * log N * √N + 50000 * log N := by
  have hN₂ := (by norm_num : (2 : ℝ) ≤ 10^19).trans hN
  have hN₁ : 1 ≤ N := by linarith
  have hW := log_cutoff_lower hN
  have hKL : (K N : ℝ) * log 10 ≤ log N := by
    have := Real.log_nonneg (η_bounds hN₁).1
    rw [← log_cutoff_decomposition hN₁] at this
    linarith
  have hKW : 2 * (K N : ℝ) ≤ log N :=
    (mul_le_mul_of_nonneg_right log_ten_bounds.1.le (Nat.cast_nonneg _)).trans
      ((mul_comm _ _).trans_le hKL)
  rw [b.integral_eq_sum hN₂]
  exact (b.primeCount_approx schoenfeld_psi hN₁).trans (by linarith)

private theorem denominator_errors {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    |(Nat.primeCounting ⌊N⌋₊ : ℝ) - (∫ t in (2 : ℝ)..N, 1 / log t)| ≤
      20 * log N * √N + 50000 * log N ∧
    |((Nat.primeCounting ⌊N⌋₊ : ℝ) - 4) - (∫ t in (2 : ℝ)..N, 1 / log t)| ≤
      20 * log N * √N + 50000 * log N := by
  have hN₂ := (by norm_num : (2 : ℝ) ≤ 10^19).trans hN
  have hW := log_cutoff_lower hN
  have hroot : 0 ≤ √N * log N := mul_nonneg (sqrt_nonneg N) (by linarith)
  have ha := primeApprox_le schoenfeld_psi (show 1 ≤ N by linarith)
  rw [li, ite_eq_left hN₂] at ha
  refine ⟨ha.trans (by nlinarith), ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The normalized numerator remainder uses the explicit zeroth and centered first moments. -/
private theorem normalized_numerator (b : DecimalBlock) {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    |log N / N * b.primeCount N - b.mass (η N) -
        (b.mass (η N) + b.centeredMoment (η N)) / log N| < 5 / (log N)^2 := by
  have hN₁ := (by norm_num : (1 : ℝ) ≤ 10^19).trans hN
  have hm := b.cutoff_moments hN₁
  have hz := normalizedCount (zero_lt_one.trans_le hN₁) (log_cutoff_lower hN)
    (weight_measurable b.value) (weight_nonneg b.value) (weight_le_one b.value)
    (b.numerator_error hN)
  rw [hm.1, show (∫ u in (0 : ℝ)..1, weight b.value (N * u) * (-log u)) =
    b.mass (η N) + b.centeredMoment (η N) by linarith [hm.2]] at hz
  exact hz

/-- Both inclusive counts have the same strict normalized remainder. -/
private theorem normalized_denominators {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    |log N / N * (Nat.primeCounting ⌊N⌋₊ : ℝ) - 1 - 1 / log N| < 5 / (log N)^2 ∧
    |log N / N * ((Nat.primeCounting ⌊N⌋₊ : ℝ) - 4) - 1 - 1 / log N| < 5 / (log N)^2 := by
  have hNp := (by norm_num : (0 : ℝ) < 10^19).trans_le hN
  have hW := log_cutoff_lower hN
  have estimate {C : ℝ}
      (hC : |C - (∫ t in (2 : ℝ)..N, 1 / log t)| ≤ 20 * log N * √N + 50000 * log N) :
      |log N / N * C - 1 - 1 / log N| < 5 / (log N)^2 := by
    simpa only [one_mul, one_moments.1, one_moments.2] using
      normalizedCount hNp hW (w := fun _ ↦ 1) measurable_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hC
  exact ⟨estimate (denominator_errors hN).1, estimate (denominator_errors hN).2⟩

private theorem ratio_band (b : DecimalBlock) {N C : ℝ} (hN : (10 : ℝ)^19 ≤ N)
    (hC : |log N / N * C - 1 - 1 / log N| < 5 / (log N)^2) :
    1 ≤ log N / N * C ∧ 0 < C ∧
      |b.primeCount N / C - b.mass (η N) - b.centeredMoment (η N) / log N| <
        12 / (log N)^2 ∧
      |b.primeCount N / C - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| <
        15 / ((K N : ℝ) * log 10)^2 := by
  let W := log N
  let L := (K N : ℝ) * log 10
  let X := W / N * b.primeCount N
  let Y := W / N * C
  let p := b.mass (η N)
  let m := ∫ u in (0 : ℝ)..1, weight b.value (N * u) * (-log u)
  have hN₁ := (by norm_num : (1 : ℝ) ≤ 10^19).trans hN
  have hNp := zero_lt_one.trans_le hN₁
  have hW := log_cutoff_lower hN
  have hWp : 0 < W := by linarith
  have hK := decade_pos hN
  have hLp : 0 < L := mul_pos hK (by linarith [log_ten_bounds.1])
  have hm := b.cutoff_moments hN₁
  have hmoment : m - p = b.centeredMoment (η N) := hm.2
  have hx : |X - p - m / W| < 5 / W^2 := by
    rw [show m = p + b.centeredMoment (η N) by linarith]
    exact b.normalized_numerator hN
  have hb := bounded_weight_moments (w := fun u ↦ weight b.value (N * u))
    ((weight_measurable b.value).comp (measurable_const.mul measurable_id))
    (fun u ↦ weight_nonneg b.value (N * u)) (fun u ↦ weight_le_one b.value (N * u))
  rw [hm.1] at hb
  have hdiv := division_bound (X := X) (Y := Y) (p := p) (q := m) hW hb.1 hb.2 hx hC
  have hscale_pos := div_pos hWp hNp
  have hCp : 0 < C := by
    have hy : 0 < W / N * C := zero_lt_one.trans_le hdiv.1
    by_contra! hc
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hc)) hy
  have hXY : X / Y = b.primeCount N / C := mul_div_mul_left _ _ hscale_pos.ne'
  refine ⟨hdiv.1, hCp, ?_, ?_⟩
  · simpa only [hXY, hmoment] using hdiv.2
  have hη := η_bounds hN₁
  have hWL : W - L = log (η N) := log_cutoff_decomposition hN₁
  have hWL₀ : 0 ≤ W - L := by rw [hWL]; exact Real.log_nonneg hη.1
  have hWL₁ : W - L < 3 := by
    rw [hWL]
    exact (Real.log_lt_log (zero_lt_one.trans_le hη.1) hη.2).trans log_ten_bounds.2
  have hcoefficient : (m - p) / L = b.prefixCoefficient (η N) / (K N : ℝ) := by
    change (m - p) / ((K N : ℝ) * log 10) = _
    rw [hmoment, prefixCoefficient]
    ring
  have hchange : |(m - p) / W - (m - p) / L| < 3 / L^2 := by
    have he : (m - p) / W - (m - p) / L = -(m - p) * (W - L) / (W * L) := by
      field_simp [hWp.ne', hLp.ne']
      ring
    have hdiff : |m - p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hb.1.2, hb.2.1], by linarith [hb.1.1, hb.2.2]⟩
    rw [he, abs_div, abs_mul, abs_neg, abs_of_nonneg hWL₀, abs_of_pos (mul_pos hWp hLp)]
    calc
      _ ≤ (W - L) / (W * L) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hWp hLp).le
        simpa using mul_le_mul_of_nonneg_right hdiff hWL₀
      _ < 3 / (W * L) := div_lt_div_of_pos_right hWL₁ (mul_pos hWp hLp)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hLp)
        nlinarith [mul_nonneg hWL₀ hLp.le]
  rw [← hXY, ← hcoefficient]
  change |X / Y - p - (m - p) / L| < _
  calc
    _ = |(X / Y - p - (m - p) / W) + ((m - p) / W - (m - p) / L)| := by
      congr 1
      ring
    _ ≤ |X / Y - p - (m - p) / W| + |(m - p) / W - (m - p) / L| := abs_add_le _ _
    _ < 12 / W^2 + 3 / L^2 := add_lt_add hdiv.2 hchange
    _ ≤ 15 / L^2 := by
      have hle : 12 / W^2 ≤ 12 / L^2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hLp)
        have hLW : L ≤ W := by linarith
        gcongr
      calc
        _ ≤ 12 / L^2 + 3 / L^2 := add_le_add_left hle _
        _ = _ := by rw [← add_div]; norm_num

/-- The ratio band, uniformly in all decimal blocks, with the all-primes denominator. -/
theorem strict_prefix_band (b : DecimalBlock) {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    1 ≤ log N / N * (Nat.primeCounting ⌊N⌋₊ : ℝ) ∧
    0 < (Nat.primeCounting ⌊N⌋₊ : ℝ) ∧
    |b.primeCount N / (Nat.primeCounting ⌊N⌋₊ : ℝ) -
        b.mass (η N) - b.centeredMoment (η N) / log N| < 12 / (log N)^2 ∧
    |b.primeCount N / (Nat.primeCounting ⌊N⌋₊ : ℝ) -
        b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| <
      15 / ((K N : ℝ) * log 10)^2 ∧
    15 / ((K N : ℝ) * log 10)^2 < 3 / (K N : ℝ)^2 := by
  obtain ⟨hy, hp, hw, hr⟩ := b.ratio_band hN (normalized_denominators hN).1
  exact ⟨hy, hp, hw, hr, decade_error_comparison hN⟩

/-- The ratio band for a two-digit block, counting only primes with at least two digits. -/
theorem strict_two_digit_band (b : DecimalBlock) (_hb : b.extra = 1)
    {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) :
    let C : ℝ := (((Nat.primesLE ⌊N⌋₊).filter (fun p ↦ 2 ≤ (Nat.digits 10 p).length)).card : ℝ)
    C = (Nat.primeCounting ⌊N⌋₊ : ℝ) - 4 ∧
    1 ≤ log N / N * C ∧ 0 < C ∧
    |b.primeCount N / C - b.mass (η N) - b.centeredMoment (η N) / log N| <
      12 / (log N)^2 ∧
    |b.primeCount N / C - b.mass (η N) - b.prefixCoefficient (η N) / (K N : ℝ)| <
      15 / ((K N : ℝ) * log 10)^2 ∧
    15 / ((K N : ℝ) * log 10)^2 < 3 / (K N : ℝ)^2 := by
  dsimp only
  have hEq := two_digit_denominator ((by norm_num : (7 : ℝ) ≤ 10^19).trans hN)
  rw [hEq]
  obtain ⟨hy, hp, hw, hr⟩ := b.ratio_band hN (normalized_denominators hN).2
  exact ⟨rfl, hy, hp, hw, hr, decade_error_comparison hN⟩

end Hyman.DecimalBlock

open Real Filter
open scoped Topology
noncomputable section

namespace Hyman.DecimalBlock

private theorem value_pos (b : DecimalBlock) : 0 < b.value :=
  (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le b.lower

private theorem clip_one (b : DecimalBlock) : b.clippedEnd 1 = b.α := by
  unfold clippedEnd
  exact max_eq_left ((min_le_right _ _).trans b.bounds.1)

/-- The power-of-ten limiting mass is the exact earlier-decade mass. -/
theorem mass_one (b : DecimalBlock) : b.mass 1 = b.δ / 9 := by
  rw [mass, clip_one]
  ring

private theorem log_jump_eq (b : DecimalBlock) :
    b.logJump = (A b.value - (b.extra : ℝ) * log 10) / (10 : ℝ)^b.extra := by
  have ha : (0 : ℝ) < b.value := by exact_mod_cast b.value_pos
  have ha' : (0 : ℝ) < b.value + 1 := by positivity
  have hq : 0 < (10 : ℝ)^b.extra := by positivity
  unfold logJump α β A
  rw [Real.log_div ha'.ne' hq.ne', Real.log_div ha.ne' hq.ne', Real.log_pow]
  ring

/-- The signed coefficient at the start of a decimal decade, for every block length. -/
theorem coefficient_one (b : DecimalBlock) :
    b.prefixCoefficient 1 =
      b.δ / 9 * ((b.extra : ℝ) + 1 + 1 / 9 - A b.value / log 10) := by
  rw [prefixCoefficient, centeredMoment, clip_one, log_jump_eq, δ, log_one]
  have hlog : log 10 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  have hq : (10 : ℝ)^b.extra ≠ 0 := by positivity
  field_simp [hlog, hq]
  ring

private theorem power_identity_of_coefficient_zero (b : DecimalBlock)
    (h : b.prefixCoefficient 1 = 0) :
    (b.value + 1)^(9 * (b.value + 1)) =
      10^(9 * (b.extra + 1) + 1) * b.value^(9 * b.value) := by
  have hd : 0 < b.δ / 9 := by unfold δ; positivity
  have hl : 0 < log 10 := Real.log_pos (by norm_num)
  rw [coefficient_one, mul_eq_zero] at h
  have hlog := h.resolve_left hd.ne'
  have hdiv : A b.value / log 10 = (b.extra : ℝ) + 1 + 1 / 9 := by linarith
  have he := (div_eq_iff hl.ne').1 hdiv
  unfold A at he
  have ha : (0 : ℝ) < b.value := by exact_mod_cast b.value_pos
  have hreal : ((b.value : ℝ) + 1)^(9 * (b.value + 1)) =
      (10 : ℝ)^(9 * (b.extra + 1) + 1) * (b.value : ℝ)^(9 * b.value) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr ?_) (Set.mem_Ioi.mpr ?_) ?_
    · positivity
    · positivity
    rw [Real.log_mul (pow_ne_zero _ (by norm_num : (10 : ℝ) ≠ 0)) (pow_ne_zero _ ha.ne')]
    simp only [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linear_combination 9 * he
  exact_mod_cast hreal

/-- The signed coefficient is nonzero by the residues of the two actual valuations modulo nine. -/
theorem coefficient_one_ne_zero (b : DecimalBlock) : b.prefixCoefficient 1 ≠ 0 := by
  intro hz
  have ht : (10 : ℕ).factorization 2 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5), add_zero]
  have hv := congrArg (fun n : ℕ ↦ n.factorization 2) (b.power_identity_of_coefficient_zero hz)
  change ((b.value + 1)^(9 * (b.value + 1))).factorization 2 =
    (10^(9 * (b.extra + 1) + 1) * b.value^(9 * b.value)).factorization 2 at hv
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ b.value_pos.ne'),
    Finsupp.add_apply] at hv
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, ht, mul_one] at hv
  have residues := congrArg (fun n : ℕ ↦ n % 9) hv
  simp [Nat.add_mod, Nat.mul_assoc] at residues

private theorem decade_coordinates (j : ℕ) : K ((10 : ℝ)^j) = j ∧ η ((10 : ℝ)^j) = 1 := by
  have hK : K ((10 : ℝ)^j) = j := by
    simp [K, Real.logb_pow]
  exact ⟨hK, by rw [η, hK, div_self (by positivity)]⟩

/-- An explicit error estimate for the signed decade rate, uniform in the decimal block. -/
private theorem signed_decade_band (b : DecimalBlock) {j : ℕ} (hj : 19 ≤ j) :
    |(j : ℝ) * (b.primeCount ((10 : ℝ)^j) /
        (Nat.primeCounting ⌊(10 : ℝ)^j⌋₊ : ℝ) - b.δ / 9) -
      b.prefixCoefficient 1| < 3 / (j : ℝ) := by
  have hcut : (10 : ℝ)^19 ≤ (10 : ℝ)^j := pow_le_pow_right₀ (by norm_num) hj
  obtain ⟨hK, hη⟩ := decade_coordinates j
  obtain ⟨_, _, _, hband, hscale⟩ := b.strict_prefix_band hcut
  rw [hK, hη, b.mass_one] at hband
  rw [hK] at hscale
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have he :
      (j : ℝ) * (b.primeCount ((10 : ℝ)^j) /
          (Nat.primeCounting ⌊(10 : ℝ)^j⌋₊ : ℝ) - b.δ / 9) -
        b.prefixCoefficient 1 =
      (j : ℝ) * (b.primeCount ((10 : ℝ)^j) /
          (Nat.primeCounting ⌊(10 : ℝ)^j⌋₊ : ℝ) - b.δ / 9 -
          b.prefixCoefficient 1 / (j : ℝ)) := by
    field_simp
  rw [he, abs_mul, abs_of_pos hjp]
  calc
    _ < (j : ℝ) * (3 / (j : ℝ)^2) := mul_lt_mul_of_pos_left (hband.trans hscale) hjp
    _ = _ := by field_simp

/-- Along exact powers of ten the scaled signed deviation tends to the nonzero coefficient. -/
theorem signed_decade_limit (b : DecimalBlock) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * (b.primeCount ((10 : ℝ)^j) /
      (Nat.primeCounting ⌊(10 : ℝ)^j⌋₊ : ℝ) - b.δ / 9))
      atTop (𝓝 (b.prefixCoefficient 1)) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  refine ⟨max 19 n, fun j hj ↦ ?_⟩
  have hj₁ : 19 ≤ j := (le_max_left _ _).trans hj
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjn : (n : ℝ) ≤ j := by exact_mod_cast (le_max_right 19 n).trans hj
  have hsmall : 3 / (j : ℝ) < ε := by
    apply (div_lt_iff₀ hj₀).2
    have h := (div_lt_iff₀ hε).1 (hn.trans_le hjn)
    rwa [mul_comm] at h
  rw [Real.dist_eq]
  exact (b.signed_decade_band hj₁).trans hsmall
