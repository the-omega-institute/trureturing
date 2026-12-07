/- GID: D5/S3/Weil/Analytic/NymanContinuousRieszRate
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanContinuousRieszRate
   mirror-E: none(waiver:unbounded-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform positive-half-line Riesz convergence across continuous Nyman weights. -/

import D5.S3.Weil.Analytic.NymanRieszHalflineRate

/-! Continuous real weights for actual damped Nyman fractional-part syntheses. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Weil.Analytic.NymanContinuousRieszRate

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ArithmeticFunction.Moebius
open D5.S3.Weil.Analytic.NymanRieszHalflineRate
open D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

private def rieszLoss (cutoff : ℝ) (n : ℕ) : ℝ := min 1 ((n : ℝ) / cutoff)
private def tailCoefficient (damping : ℝ) (n : ℕ) : ℂ :=
  (μ n : ℂ) * (((n : ℝ) ^ (-2 * damping - 1) : ℝ) : ℂ)

private theorem rieszLoss_le_power {cutoff exponent : ℝ} (hcutoff : 0 < cutoff)
    (hexponent : 0 < exponent) (hexponent₁ : exponent ≤ 1) (n : ℕ) :
    rieszLoss cutoff n ≤ ((n : ℝ) / cutoff) ^ exponent := by
  let z := (n : ℝ) / cutoff
  have hz : 0 ≤ z := div_nonneg (Nat.cast_nonneg n) hcutoff.le
  change min 1 z ≤ z ^ exponent
  by_cases hz₀ : z = 0
  · simp [hz₀, Real.zero_rpow hexponent.ne']
  rcases le_total z 1 with h | h
  · rw [min_eq_right h]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hz (Ne.symm hz₀)) h hexponent₁)
  · rw [min_eq_left h]
    exact Real.one_le_rpow h hexponent.le

private theorem tailCoefficient_bound (damping : ℝ) (n : ℕ) :
    ‖tailCoefficient damping n‖ ≤ (n : ℝ) ^ (-2 * damping - 1) := by
  unfold tailCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  apply mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem riesz_error_term_bound {damping exponent cutoff : ℝ}
    (hcutoff : 0 < cutoff) (hexponent : 0 < exponent) (hexponent₁ : exponent ≤ 1) (n : ℕ) :
    ‖(rieszLoss cutoff n : ℂ) * tailCoefficient damping n‖ ≤
      cutoff ^ (-exponent) * (n : ℝ) ^ (-2 * damping - 1 + exponent) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hright : 0 ≤ cutoff ^ (-exponent) * (0 : ℝ) ^ (-2 * damping - 1 + exponent) :=
      mul_nonneg (Real.rpow_nonneg hcutoff.le _) (Real.rpow_nonneg le_rfl _)
    simpa [rieszLoss, tailCoefficient, ArithmeticFunction.map_zero] using hright
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 ≤ rieszLoss cutoff n := le_min zero_le_one (div_nonneg hnR.le hcutoff.le)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  calc
    _ ≤ ((n : ℝ) / cutoff) ^ exponent * (n : ℝ) ^ (-2 * damping - 1) :=
      mul_le_mul (rieszLoss_le_power hcutoff hexponent hexponent₁ n)
        (tailCoefficient_bound damping n) (norm_nonneg _) (Real.rpow_nonneg (div_nonneg hnR.le hcutoff.le) _)
    _ = _ := by
      rw [Real.div_rpow hnR.le hcutoff.le, Real.rpow_neg hcutoff.le, Real.rpow_add hnR]
      ring

private theorem riesz_scalar_error {damping exponent cutoff : ℝ}
    (hcutoff : 0 < cutoff) (hexponent : 0 < exponent)
    (hexponent₁ : exponent ≤ 1) (hexponent₂ : exponent < 2 * damping) :
    Summable (fun n => ‖(rieszLoss cutoff n : ℂ) * tailCoefficient damping n‖) ∧
      ‖∑' n, (rieszLoss cutoff n : ℂ) * tailCoefficient damping n‖ ≤
        cutoff ^ (-exponent) * ∑' n : ℕ, (n : ℝ) ^ (-2 * damping - 1 + exponent) := by
  have hs := (Real.summable_nat_rpow.mpr (show -2 * damping - 1 + exponent < (-1 : ℝ) by linarith)).mul_left
    (cutoff ^ (-exponent))
  have hterm := riesz_error_term_bound (damping := damping) hcutoff hexponent hexponent₁
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  rw [← tsum_mul_left]
  exact hsum.tsum_le_tsum hterm hs

private theorem mobius_fractional_tail (damping : ℝ) {x : ℝ} (hx : 1 < x) (n : ℕ) :
    ((μ n : ℂ) / (n : ℂ) ^ (2 * (damping : ℂ))) * ((Int.fract (1 / ((n : ℝ) * x)) : ℝ) : ℂ)
      = (x⁻¹ : ℝ) * tailCoefficient damping n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tailCoefficient, ArithmeticFunction.map_zero]
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfract := realSourceVector_tail (n : ℝ) hn₁ hx
  change Int.fract (1 / ((n : ℝ) * x)) = 1 / ((n : ℝ) * x) at hfract
  rw [hfract, tailCoefficient, show -2 * damping - 1 = -(2 * damping) + (-1 : ℝ) by ring,
    Real.rpow_add hn₀, Real.rpow_neg_one, Real.rpow_neg hn₀.le, ofReal_mul, ofReal_inv,
    ofReal_inv, ofReal_cpow hn₀.le]
  push_cast
  rw [div_eq_mul_inv, one_div, mul_inv_rev]
  ring

private theorem tailCoefficient_summable {damping : ℝ} (he : 0 < damping) :
    Summable (tailCoefficient damping) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (tailCoefficient_bound damping)
  exact Real.summable_nat_rpow.mpr (by linarith : -2 * damping - 1 < (-1 : ℝ))

private theorem weighted_tail_shape (damping cutoff : ℝ) {x : ℝ} (hx : 1 < x) :
    weighted damping cutoff x =
      ((x : ℂ) ^ (-(damping : ℂ)) * (x⁻¹ : ℝ)) *
      ∑ n ∈ Finset.Icc 1 ⌊cutoff⌋₊, (1 - (n : ℂ) / (cutoff : ℂ)) * tailCoefficient damping n := by
  unfold weighted
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_right_comm (((μ n : ℂ) / (n : ℂ) ^ (2 * (damping : ℂ)))) ,
    mobius_fractional_tail damping hx]
  ring

private theorem infinite_tail_shape (damping : ℝ) {x : ℝ} (hx : 1 < x) :
    infinite damping x = ((x : ℂ) ^ (-(damping : ℂ)) * (x⁻¹ : ℝ)) * ∑' n, tailCoefficient damping n := by
  unfold infinite
  rw [mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  exact mobius_fractional_tail damping hx

private theorem tail_cutoff_difference {damping cutoff : ℝ} (he : 0 < damping)
    (hcutoff : 0 < cutoff) :
    (∑' n, tailCoefficient damping n) -
      ∑ n ∈ Finset.Icc 1 ⌊cutoff⌋₊, (1 - (n : ℂ) / (cutoff : ℂ)) * tailCoefficient damping n =
        ∑' n, (rieszLoss cutoff n : ℂ) * tailCoefficient damping n := by
  let support := Finset.Icc 1 ⌊cutoff⌋₊
  let retained (n : ℕ) :=
    if n ∈ support then (1 - (n : ℂ) / (cutoff : ℂ)) * tailCoefficient damping n else 0
  have hs : Summable retained := summable_of_ne_finset_zero (s := support) (fun n hn => ite_eq_right hn)
  have htsum : ∑' n, retained n =
      ∑ n ∈ support, (1 - (n : ℂ) / (cutoff : ℂ)) * tailCoefficient damping n := by
    rw [tsum_eq_sum (s := support) (fun n hn => ite_eq_right hn)]
    exact Finset.sum_congr rfl (fun n hn => ite_eq_left hn)
  change (∑' n, tailCoefficient damping n) -
    (∑ n ∈ support, (1 - (n : ℂ) / (cutoff : ℂ)) * tailCoefficient damping n) = _
  rw [← htsum, ← (tailCoefficient_summable he).tsum_sub hs]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [retained, support, tailCoefficient, ArithmeticFunction.map_zero]
  have hiff : n ∈ support ↔ (n : ℝ) ≤ cutoff := by
    simp only [support, Finset.mem_Icc, show 1 ≤ n from hn, true_and]
    exact Nat.le_floor_iff hcutoff.le
  by_cases h : n ∈ support
  · rw [show retained n = _ from ite_eq_left h, rieszLoss,
      min_eq_right (div_le_one hcutoff |>.mpr (hiff.mp h)), ofReal_div, ofReal_natCast]
    ring
  · rw [show retained n = 0 from ite_eq_right h, rieszLoss,
      min_eq_left ((one_le_div hcutoff).mpr (le_of_lt (lt_of_not_ge (hiff.not.mp h)))),
      ofReal_one, one_mul, sub_zero]

private theorem weighted_prefactor_norm {damping weight x : ℝ} (hx : 1 < x)
    (he : 0 ≤ damping) (hk : weight ≤ 1) (z : ℂ) :
    ‖((x ^ (weight * damping) : ℝ) : ℂ) *
        ((x : ℂ) ^ (-(damping : ℂ)) * (x⁻¹ : ℝ) * z)‖ ≤ x⁻¹ * ‖z‖ := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx₀.le]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx₀.le _), abs_of_nonneg (inv_nonneg.mpr hx₀.le)]
  calc
    _ = x ^ ((weight - 1) * damping) * (x⁻¹ * ‖z‖) := by
      rw [show (weight - 1) * damping = weight * damping + -damping by ring, Real.rpow_add hx₀]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hx.le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) he))

private theorem tail_difference_bound {damping exponent weight cutoff x : ℝ}
    (he : 0 < damping) (hexponent : 0 < exponent) (hexponent₁ : exponent ≤ 1)
    (hexponent₂ : exponent < 2 * damping) (hc : 0 < cutoff) (hk : weight ≤ 1) (hx : 1 < x) :
    ‖((x ^ (weight * damping) : ℝ) : ℂ) * (infinite damping x - weighted damping cutoff x)‖ ≤
      x⁻¹ * (cutoff ^ (-exponent) * ∑' n : ℕ, (n : ℝ) ^ (-2 * damping - 1 + exponent)) := by
  rw [infinite_tail_shape _ hx, weighted_tail_shape _ _ hx, ← mul_sub,
    tail_cutoff_difference he hc]
  refine (weighted_prefactor_norm hx he.le hk _).trans ?_
  exact mul_le_mul_of_nonneg_left (riesz_scalar_error hc hexponent hexponent₁ hexponent₂).2
    (inv_nonneg.mpr (zero_lt_one.trans hx).le)

private theorem integrable_inverse_square :
    IntegrableOn (fun x : ℝ => (x⁻¹) ^ 2) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt
    (show (-2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem («μ» := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
  have hpos := zero_lt_one.trans (Set.mem_Ioi.mp hx)
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_two, inv_pow]

private theorem restrict_weighted_near {exponent : ℝ} (h : 0 ≤ exponent) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioc 0 1))
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 1))) :
    IntegrableOn (fun x : ℝ => ‖((x ^ exponent : ℝ) : ℂ) * f x‖ ^ 2) (Ioc 0 1) ∧
      (∫ x in Ioc (0 : ℝ) 1, ‖((x ^ exponent : ℝ) : ℂ) * f x‖ ^ 2) ≤
        ∫ x in Ioc (0 : ℝ) 1, ‖f x‖ ^ 2 := by
  let g : ℝ → ℂ := fun x => ((x ^ exponent : ℝ) : ℂ) * f x
  have hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 1)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const exponent)).aestronglyMeasurable.mul hfmeas
  have hle : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ‖g x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem («μ» := volume) measurableSet_Ioc] with x hx
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hx.1.le hx.2 h)
  have hgi : IntegrableOn (fun x => ‖g x‖ ^ 2) (Ioc 0 1) := by
    refine hf.mono' (hg.norm.pow 2) ?_
    filter_upwards [hle] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx
  exact ⟨hgi, integral_mono_ae hgi hf hle⟩

private theorem restrict_weighted_far {f : ℝ → ℂ} {C : ℝ}
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hbound : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ x⁻¹ * C) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), ‖f x‖ ^ 2) ≤ C ^ 2 * (∫ x in Ioi (1 : ℝ), (x⁻¹) ^ 2) := by
  have hle : ∀ᵐ x ∂volume.restrict (Ioi 1), ‖f x‖ ^ 2 ≤ C ^ 2 * (x⁻¹) ^ 2 := by
    filter_upwards [ae_restrict_mem («μ» := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
    rw [← mul_pow, mul_comm C]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2
  have hb := integrable_inverse_square.const_mul (C ^ 2)
  have hf : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi 1) := by
    refine hb.mono' (hfmeas.norm.pow 2) ?_
    filter_upwards [hle] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx
  refine ⟨hf, (integral_mono_ae hf hb hle).trans_eq ?_⟩
  exact integral_const_mul ..

/-- At fixed damping the squared Riesz cutoff rate holds uniformly as the physical
weight varies from the original damping to the undamped synthesis. -/
theorem halfline_rate_continuous_weight
    {damping exponent : ℝ} (he : damping ≤ 1 / 4) (hb : 0 < exponent) (hbe : exponent < damping) :
    ∃ K : ℝ, 0 < K ∧ ∀ weight : ℝ, 0 ≤ weight → weight ≤ 1 →
      MemLp (fun x : ℝ => ((x ^ (weight * damping) : ℝ) : ℂ) * infinite damping x) 2 positiveMeasure ∧
      ∀ cutoff : ℝ, 0 < cutoff →
        MemLp (fun x : ℝ => ((x ^ (weight * damping) : ℝ) : ℂ) * weighted damping cutoff x) 2 positiveMeasure ∧
        (∫ x in Ioi (0 : ℝ), ‖((x ^ (weight * damping) : ℝ) : ℂ) *
            (infinite damping x - weighted damping cutoff x)‖ ^ 2) ≤ K * cutoff ^ (-2 * exponent) := by
  have he₀ := hb.trans hbe
  obtain ⟨hinf, K₀, hK₀, hcut⟩ := halfline_rate_fixed_damping he hb hbe
  let C := ∑' n : ℕ, (n : ℝ) ^ (-2 * damping - 1 + exponent)
  let J := ∫ x in Ioi (1 : ℝ), (x⁻¹) ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  refine ⟨K₀ + C ^ 2 * J, by positivity, ?_⟩
  intro weight hw₀ hw₁
  let multiplier (x : ℝ) : ℂ := ((x ^ (weight * damping) : ℝ) : ℂ)
  have hmult : Measurable multiplier :=
    Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)
  have hnearμ : volume.restrict (Ioc (0 : ℝ) 1) ≤ positiveMeasure :=
    Measure.restrict_mono_set volume Ioc_subset_Ioi_self
  have hfarμ : volume.restrict (Ioi (1 : ℝ)) ≤ positiveMeasure :=
    Measure.restrict_mono_set volume (Ioi_subset_Ioi zero_le_one)
  have hnear : AEStronglyMeasurable (infinite damping) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hinf.aestronglyMeasurable.mono_measure hnearμ
  have hnearSq : IntegrableOn (fun x => ‖infinite damping x‖ ^ 2) (Ioc (0 : ℝ) 1) :=
    ((memLp_two_iff_integrable_sq_norm hinf.aestronglyMeasurable).mp hinf).mono_measure hnearμ
  have hIfar := restrict_weighted_far
    ((hmult.aestronglyMeasurable.mul hinf.aestronglyMeasurable).mono_measure hfarμ)
    (fun x hx => by
      change ‖multiplier x * infinite damping x‖ ≤
        x⁻¹ * ‖∑' n, tailCoefficient damping n‖
      rw [infinite_tail_shape _ hx]
      exact weighted_prefactor_norm hx he₀.le hw₁ _)
  have hInf : MemLp (fun x => multiplier x * infinite damping x) 2 positiveMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (hmult.aestronglyMeasurable.mul hinf.aestronglyMeasurable)).2
    change IntegrableOn _ (Ioi (0 : ℝ))
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨(restrict_weighted_near (mul_nonneg hw₀ he₀.le) hnearSq hnear).1, hIfar.1⟩
  refine ⟨hInf, ?_⟩
  intro cutoff hc₀
  obtain ⟨hfinite, hdiff, hRate⟩ := hcut cutoff hc₀
  let f (x : ℝ) := infinite damping x - weighted damping cutoff x
  have hf : AEStronglyMeasurable f positiveMeasure :=
    hinf.aestronglyMeasurable.sub hfinite.aestronglyMeasurable
  have hnearDiff := restrict_weighted_near (mul_nonneg hw₀ he₀.le)
    (hdiff.mono_measure hnearμ) (hf.mono_measure hnearμ)
  have hfarDiff := restrict_weighted_far
    ((hmult.aestronglyMeasurable.mul hf).mono_measure hfarμ)
    (fun x hx => tail_difference_bound he₀ hb (by linarith) (by linarith) hc₀ hw₁ hx)
  have hg : MemLp (fun x => multiplier x * f x) 2 positiveMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (hmult.aestronglyMeasurable.mul hf)).2
    change IntegrableOn _ (Ioi (0 : ℝ))
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨hnearDiff.1, hfarDiff.1⟩
  have hF : MemLp (fun x => multiplier x * weighted damping cutoff x) 2 positiveMeasure := by
    convert hInf.sub hg using 1
    funext x
    change multiplier x * weighted damping cutoff x =
      multiplier x * infinite damping x - multiplier x * f x
    dsimp [f]
    ring
  refine ⟨hF, ?_⟩
  have hnearRate : (∫ x in Ioc (0 : ℝ) 1, ‖f x‖ ^ 2) ≤ K₀ * cutoff ^ (-2 * exponent) :=
    (setIntegral_mono_set hdiff (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (fun _ hx => Ioc_subset_Ioi_self hx))).trans hRate
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi le_rfl
  have hp : (cutoff ^ (-exponent)) ^ 2 = cutoff ^ (-2 * exponent) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]
    congr 1
    norm_num
    ring
  change (∫ x in Ioi (0 : ℝ), ‖multiplier x * f x‖ ^ 2) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union hdisj measurableSet_Ioi hnearDiff.1 hfarDiff.1]
  calc
    _ ≤ K₀ * cutoff ^ (-2 * exponent) + (cutoff ^ (-exponent) * C) ^ 2 * J :=
      add_le_add (hnearDiff.2.trans hnearRate) hfarDiff.2
    _ = _ := by rw [mul_pow, hp]; ring

#print axioms halfline_rate_continuous_weight

end

end D5.S3.Weil.Analytic.NymanContinuousRieszRate
