/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.Prod]
   utility: none
   digest: The integrated residual after subtraction of the first exponential term. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass

/-! A cubic moment of the squared-gap residual and the quartic error after its subtraction. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
open D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (gapDefect_ge_normalized_mass depthRemainder depthRemainderMass depthQuadraticDefect
    depthRemainder_difference depthRemainder_bound integrable_depthRemainder
    depthQuadraticDefect_eq_integral)
open D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
  (gapDefect gapDefect_mul_sq_le cauchyTail cauchyTail_integrable cauchyTail_mass)
open D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor nodeFactor_mem)
open D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
  (integral_deficit weighted_exp_ae_pos weighted_exp_deficit
    weighted_exponential_integral_factorization iteratedDeriv_clamped_rpow_add)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (expMeasure_one_density normalizedGamma_integral simplexCoords simplexCoords_eq_Ak simplexMeasure)
open D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing (chart)

private noncomputable def deficit (t u : ℝ) : ℝ :=
  1 - Real.exp (-t / u ^ 2)

private theorem integrated_parameter_deficit {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u) :
    y - u ^ 2 * deficit y u = ∫ t in Ioc 0 y, deficit t u := by
  have hderiv (t : ℝ) : HasDerivAt
      (fun x : ℝ => x + u ^ 2 * Real.exp (-x / u ^ 2)) (deficit t u) t := by
    convert (hasDerivAt_id t).add
      (((hasDerivAt_id t).neg.div_const (u ^ 2)).exp.const_mul (u ^ 2)) using 1
    · rfl
    · simp only [deficit, id_eq, Pi.neg_apply]
      field_simp [hu.ne']
      ring
  have hint : IntervalIntegrable (fun t => deficit t u) volume 0 y := by
    have hcont : Continuous (fun t => deficit t u) := by
      unfold deficit
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  unfold deficit
  simp only [neg_zero, zero_div, Real.exp_zero, zero_add]
  ring

private theorem deficit_nonneg {t u : ℝ} (ht : 0 ≤ t) : 0 ≤ deficit t u := by
  unfold deficit
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg u)))

private theorem deficit_bound {t u : ℝ} (hu : 0 < u) :
    deficit t u ≤ (1 + t) * (1 + u ^ 2)⁻¹ := by
  have h₁ : deficit t u ≤ 1 :=
    sub_le_self _ (Real.exp_pos _).le
  have h₂ : deficit t u * u ^ 2 ≤ t := by
    apply (le_div_iff₀ (sq_pos_of_pos hu)).mp
    unfold deficit
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(t / u ^ 2))]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)]
  linear_combination h₁ + h₂

private theorem deficit_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (deficit t) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + t)).integrableOn.mono' ?_ ?_
  · have hm : Measurable (deficit t) := by unfold deficit; fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (deficit_nonneg ht)]
    exact deficit_bound hu

private theorem integrated_subtracted_deficit (y : ℝ) (hy : 0 ≤ y) :
    (∫ u : ℝ in Ioi 0, (y - u ^ 2 * deficit y u)) =
      √Real.pi * (y ^ (3 / 2 : ℝ) / (3 / 2)) := by
  let mt := (volume : Measure ℝ).restrict (Ioc 0 y)
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun tu => deficit tu.1 tu.2
  have hfmeas : Measurable f := by unfold f deficit; fun_prop
  have hval : ∀ᵐ t ∂mt, (∫ u, f (t, u) ∂mu) = √(Real.pi * t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact integral_deficit t ht.1.le
  have hnorm : ∀ᵐ t ∂mt, (∫ u, ‖f (t, u)‖ ∂mu) = √(Real.pi * t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc, hval] with t ht h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun u =>
      Real.norm_of_nonneg (deficit_nonneg ht.1.le))
  have hcont : Continuous (fun t : ℝ => √(Real.pi * t)) := by fun_prop
  have hg : Integrable (fun t : ℝ => √(Real.pi * t)) mt :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable f (mt.prod mu) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr
      ⟨?_, hg.congr (Filter.EventuallyEq.symm hnorm)⟩
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact deficit_integrable ht.1.le
  calc
    (∫ u : ℝ in Ioi 0, (y - u ^ 2 * deficit y u)) =
        ∫ u, ∫ t, f (t, u) ∂mt ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact integrated_parameter_deficit hy hu
    _ = ∫ t, ∫ u, f (t, u) ∂mu ∂mt := (integral_integral_swap hf).symm
    _ = ∫ t in Ioc 0 y, √(Real.pi * t) := integral_congr_ae hval
    _ = _ := by
      simp_rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_eq_rpow]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hy,
        integral_rpow (Or.inl (by norm_num))]
      norm_num

private theorem integrated_residual_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hYm : Measurable Y) (hY : ∀ᵐ x ∂μ, 0 ≤ Y x)
    (hYint : Integrable Y μ)
    (hi : IntegrableOn (fun u : ℝ => ∫ x, (Y x - u ^ 2 * deficit (Y x) u) ∂μ) (Ioi 0)) :
    (∫ u : ℝ in Ioi 0, ∫ x, (Y x - u ^ 2 * deficit (Y x) u) ∂μ) =
      (√Real.pi / (3 / 2)) * ∫ x, Y x ^ (3 / 2 : ℝ) ∂μ := by
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × Ω → ℝ := fun ux => Y ux.2 - ux.1 ^ 2 * deficit (Y ux.2) ux.1
  have hfmeas : Measurable f := by
    unfold f deficit
    fun_prop
  have hsection (u : ℝ) (hu : 0 < u) : ∀ᵐ x ∂μ, 0 ≤ f (u, x) ∧ f (u, x) ≤ Y x := by
    filter_upwards [hY] with x hx
    change 0 ≤ Y x - u ^ 2 * deficit (Y x) u ∧ Y x - u ^ 2 * deficit (Y x) u ≤ Y x
    refine ⟨?_, sub_le_self _ (mul_nonneg (sq_nonneg u) (deficit_nonneg hx))⟩
    rw [integrated_parameter_deficit hx hu]
    exact setIntegral_nonneg measurableSet_Ioc (fun t ht => deficit_nonneg ht.1.le)
  have hf : Integrable f (mu.prod μ) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      refine hYint.mono'
        (hfmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [hsection u hu] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
    · refine hi.congr ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact integral_congr_ae ((hsection u hu).mono (fun x hx => (Real.norm_of_nonneg hx.1).symm))
  change (∫ u, ∫ x, f (u, x) ∂μ ∂mu) = _
  rw [integral_integral_swap hf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hY] with x hx
  change (∫ u in Ioi (0 : ℝ), (Y x - u ^ 2 * deficit (Y x) u)) = _
  rw [integrated_subtracted_deficit _ hx]
  ring

private noncomputable def squaredGapSum {L : ℕ} (p : Fin L → ℝ) : ℝ := ∑ i, (p i) ^ 2

private theorem squaredGapSum_nonneg {L : ℕ} (p : Fin L → ℝ) : 0 ≤ squaredGapSum p :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (p i))

private noncomputable def residual {L : ℕ} (p : Fin L → ℝ) (u : ℝ) : ℝ :=
  squaredGapSum p - gapDefect p u * u ^ 2

private theorem residual_bounds {L : ℕ} (p : Fin L → ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ residual p u ∧ residual p u ≤ (squaredGapSum p) ^ 2 / (u ^ 2 + squaredGapSum p) := by
  let S := squaredGapSum p
  change 0 ≤ S - gapDefect p u * u ^ 2 ∧
    S - gapDefect p u * u ^ 2 ≤ S ^ 2 / (u ^ 2 + S)
  refine ⟨sub_nonneg.mpr (gapDefect_mul_sq_le p hu), ?_⟩
  have hlower := gapDefect_ge_normalized_mass p hu
  dsimp only at hlower
  rw [← Finset.sum_div] at hlower
  change S / u ^ 2 / (1 + S / u ^ 2) ≤ gapDefect p u at hlower
  have hS : 0 ≤ S := squaredGapSum_nonneg p
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hratio : 0 < 1 + S / u ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hS hu2.le)
  have hden : 0 < u ^ 2 + S := add_pos_of_pos_of_nonneg hu2 hS
  have hscaled : (S / u ^ 2 / (1 + S / u ^ 2)) * u ^ 2 =
      S * u ^ 2 / (u ^ 2 + S) := by
    field_simp [hu.ne', hratio.ne', hden.ne']
  have hproduct := mul_le_mul_of_nonneg_right hlower hu2.le
  rw [hscaled] at hproduct
  calc
    _ ≤ S - S * u ^ 2 / (u ^ 2 + S) := sub_le_sub_left hproduct S
    _ = _ := by field_simp [hden.ne']; ring

private theorem residual_measurable {L : ℕ} (p : Fin L → ℝ) : Measurable (residual p) := by
  unfold residual gapDefect nodeFactor
  fun_prop

private theorem residual_integrable {L : ℕ} (p : Fin L → ℝ) :
    IntegrableOn (residual p) (Ioi 0) := by
  let S := squaredGapSum p
  have hS : 0 ≤ S := squaredGapSum_nonneg p
  refine (integrable_inv_one_add_sq.const_mul (S ^ 2 + S)).integrableOn.mono' ?_ ?_
  · exact (residual_measurable p).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hpos : 0 < u := hu
    have h := residual_bounds p hpos
    rw [Real.norm_eq_abs, abs_of_nonneg h.1, ← div_eq_mul_inv]
    refine h.2.trans ?_
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hpos
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hu2 hS) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg S) hS, mul_nonneg hS (sq_nonneg u)]

/-- The mass of the residual after subtracting the squared-gap contribution. -/
noncomputable def cubicGapMass {L : ℕ} (p : Fin L → ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), residual p u

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem exp_unit_mean :
    Integrable (fun t : ℝ => t) (expMeasure 1) ∧ (∫ t, t ∂expMeasure 1) = 1 := by
  rw [expMeasure_one_density]
  have hpoint (t : ℝ) : (Real.exp (-t) : ℝ) * t = Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by
    norm_num
  constructor
  · refine (integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    change IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Ioi 0)
    simp_rw [hpoint]
    exact Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)]
    · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hpoint,
        ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)]
      simp
    · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

/-- The cubic gap mass is the three-halves moment of a weighted sum of exponentials. -/
theorem cubicGapMass_eq_fractional_moment (n : ℕ) :
    let M := cubicGapMass (L := n + 1)
    ∀ p : Fin (n + 1) → ℝ, M p = (8 / (3 * √Real.pi)) *
      ∫ x : Fin (n + 1) → ℝ, (∑ i, (p i) ^ 2 * x i) ^ (3 / 2 : ℝ)
        ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1) := by
  dsimp only
  intro p
  let μ := Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let Y (x : Fin (n + 1) → ℝ) := ∑ i, (p i) ^ 2 * x i
  have hYm : Measurable Y :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  have hY : ∀ᵐ x ∂μ, 0 ≤ Y x := by
    filter_upwards [weighted_exp_ae_pos n] with x hx
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hx i).le)
  have hcoord_preserving (i : Fin (n + 1)) : MeasurePreserving (fun x => x i) μ (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin (n + 1) => expMeasure 1) i
  have hcoord (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → ℝ => x i) μ :=
    (hcoord_preserving i).integrable_comp_of_integrable exp_unit_mean.1
  have hYint : Integrable Y μ :=
    integrable_finsetSum _ (fun i _ => (hcoord i).const_mul ((p i) ^ 2))
  have hYmean : (∫ x, Y x ∂μ) = squaredGapSum p := by
    unfold Y squaredGapSum
    rw [integral_finsetSum _ (fun i _ => (hcoord i).const_mul ((p i) ^ 2))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have hi : (∫ x : Fin (n + 1) → ℝ, x i ∂μ) = 1 := by
      have hi_map := integral_map (μ := μ) (hcoord_preserving i).measurable.aemeasurable
        (f := fun t : ℝ => t) aestronglyMeasurable_id
      rw [(hcoord_preserving i).map_eq] at hi_map
      exact hi_map.symm.trans exp_unit_mean.2
    rw [hi, mul_one]
  have hident (u : ℝ) (hu : 0 < u) :
      (∫ x, (Y x - u ^ 2 * deficit (Y x) u) ∂μ) = residual p u := by
    have hint : Integrable (fun x => deficit (Y x) u) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · have hm : Measurable (fun x => deficit (Y x) u) := by unfold deficit; fun_prop
        exact hm.aestronglyMeasurable
      · filter_upwards [hY] with x hx
        rw [Real.norm_of_nonneg (deficit_nonneg hx)]
        exact sub_le_self _ (Real.exp_pos _).le
    rw [integral_sub hYint (hint.const_mul _), integral_const_mul, hYmean]
    have hd : (∫ x, deficit (Y x) u ∂μ) = gapDefect p u := weighted_exp_deficit n p hu
    rw [hd]
    unfold residual
    ring
  have hAE :
      (fun u : ℝ => ∫ x, (Y x - u ^ 2 * deficit (Y x) u) ∂μ)
        =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] residual p := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact hident u hu
  have hint := (residual_integrable p).congr hAE.symm
  have hm := integrated_residual_expectation μ Y hYm hY hYint hint
  unfold cubicGapMass
  rw [← integral_congr_ae hAE, hm]
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hπsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have hscale : (4 / Real.pi) * (√Real.pi / (3 / 2)) = 8 / (3 * √Real.pi) := by
    field_simp [Real.pi_ne_zero, hπ]
    nlinarith
  rw [← mul_assoc, hscale]

private theorem gamma_three_halves (n : ℕ) :
    (∫ t : ℝ, t ^ (3 / 2 : ℝ) ∂gammaMeasure (n + 1) 1) =
      (n.factorial : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + 5 / 2) := by
  rw [normalizedGamma_integral, Real.Gamma_eq_integral (by positivity)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  dsimp only
  have ht' : 0 < t := mem_Ioi.mp ht
  rw [← Real.rpow_natCast]
  rw [show (n : ℝ) + 5 / 2 - 1 = n + 3 / 2 by ring, Real.rpow_add ht']
  ring

private theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 * √Real.pi / 4 := by
  have h₁ := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h₁
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, h₁] at h₂
  linarith

/-- The cubic mass is the same simplex integral for coincident, zero, and separated knots. -/
theorem cubicGapMass_eq_simplex_integral (n : ℕ) :
    let M := cubicGapMass (L := n + 1)
    ∀ p : Fin (n + 1) → ℝ, M p = 2 * ∫ w in simplexCoords (n + 1),
      iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + 3 / 2))
        (∑ i, (p i) ^ 2 * (chart (n := n + 1)) w i) := by
  dsimp only
  intro p
  let profile (t : ℝ) := (max t 0) ^ (3 / 2 : ℝ)
  let P (w : Fin n → ℝ) := ∑ i, (p i) ^ 2 * (chart (n := n + 1)) w i
  have hp : Continuous profile := by
    exact (Real.continuous_rpow_const (by norm_num)).comp (continuous_id.max continuous_const)
  have hr : Continuous (fun t : ℝ => t ^ (3 / 2 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hmul (t : ℝ) (ht : 0 < t) (z : ℝ) :
      profile (t * z) = t ^ (3 / 2 : ℝ) * profile z := by
    unfold profile
    conv_lhs =>
      rw [← mul_zero t, ← mul_max_of_nonneg _ _ ht.le, Real.mul_rpow ht.le (le_max_right _ _)]
  rw [cubicGapMass_eq_fractional_moment n p]
  have hPos : (fun x : Fin (n + 1) → ℝ => (∑ i, (p i) ^ 2 * x i) ^ (3 / 2 : ℝ))
      =ᵐ[Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)]
      fun x => profile (∑ i, (p i) ^ 2 * x i) := by
    filter_upwards [weighted_exp_ae_pos n] with x hx
    unfold profile
    rw [max_eq_left (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i).le)]
  rw [integral_congr_ae hPos,
    weighted_exponential_integral_factorization n (fun i => (p i) ^ 2) profile
      (fun t => t ^ (3 / 2 : ℝ)) hp hr hmul, gamma_three_halves]
  unfold simplexMeasure
  rw [← simplexCoords_eq_Ak, integral_smul_measure]
  simp only [Nat.add_sub_cancel, ENNReal.toReal_natCast, smul_eq_mul]
  have hd := iteratedDeriv_clamped_rpow_add n (q := 3 / 2) (by norm_num)
  dsimp only at hd
  rw [hd, integral_const_mul]
  change 8 / (3 * √Real.pi) *
      ((n.factorial : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + 5 / 2) *
        ((n.factorial : ℝ) * ∫ w in simplexCoords (n + 1), profile (P w))) =
    2 * ((Real.Gamma ((n : ℝ) + 3 / 2 + 1) / Real.Gamma (3 / 2 + 1)) *
      ∫ w in simplexCoords (n + 1), profile (P w))
  rw [show (n : ℝ) + 3 / 2 + 1 = n + 5 / 2 by ring,
    show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, gamma_five_halves]
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hπ, hn]
  ring

private theorem residual_le_cauchyTail {L : ℕ} (p : Fin L → ℝ) {u : ℝ} (hu : 0 < u) :
    residual p u ≤ squaredGapSum p * cauchyTail (√(squaredGapSum p)) u := by
  simpa only [cauchyTail, Real.sq_sqrt (squaredGapSum_nonneg p), mul_div_assoc, pow_two]
    using (residual_bounds p hu).2

/-- The scaled Cauchy profile bounds the cubic mass by twice the cubed gap norm. -/
theorem cubicGapMass_bound {L : ℕ} :
    let M := cubicGapMass (L := L)
    ∀ p : Fin L → ℝ,
      let S := ∑ i, (p i) ^ 2
      0 ≤ M p ∧ M p ≤ 2 * S * √S := by
  dsimp only
  intro p
  let S := squaredGapSum p
  have hC := (cauchyTail_integrable (√S)).const_mul S
  have h := setIntegral_mono_on (residual_integrable p) hC.integrableOn
    measurableSet_Ioi (fun u hu => residual_le_cauchyTail p hu)
  rw [integral_const_mul, cauchyTail_mass, abs_of_nonneg (Real.sqrt_nonneg S)] at h
  have hk : 0 ≤ 4 / Real.pi := by positivity
  change 0 ≤ (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), residual p u) ∧
    (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), residual p u) ≤ 2 * S * √S
  refine ⟨mul_nonneg hk (setIntegral_nonneg measurableSet_Ioi
      (fun u hu => (residual_bounds p hu).1)), ?_⟩
  calc
    _ ≤ (4 / Real.pi) * (S * ((Real.pi / 2) * √S)) := mul_le_mul_of_nonneg_left h hk
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

private theorem weighted_spectral_deficit_integrable {L : ℕ} (p : Fin L → ℝ)
    {R : ℝ → ℝ} (hR : IntegrableOn R (Ioi 0)) (hpos : ∀ u > 0, 0 ≤ R u) :
    IntegrableOn (fun u => gapDefect p u * u ^ 2 * R u) (Ioi 0) := by
  have hD : Measurable (gapDefect p) := by unfold gapDefect nodeFactor; fun_prop
  refine (hR.const_mul (squaredGapSum p)).mono'
    ((hD.mul (measurable_id.pow_const 2)).aestronglyMeasurable.mul
      hR.aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hgap : 0 ≤ gapDefect p u := sub_nonneg.mpr (nodeFactor_mem p u).2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hgap (sq_nonneg u)) (hpos u hu0))]
  exact mul_le_mul_of_nonneg_right (gapDefect_mul_sq_le p hu0) (hpos u hu0)

/-- Subtracting the cubic gap mass leaves a nonnegative, uniformly quartic residual. -/
theorem cubic_quartic_bound (m : ℕ) :
    let J := depthRemainderMass m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
      let S := ∑ i, (p i) ^ 2
      let E := depthRemainder m (n + 2) a 0 * cubicGapMass p -
        (J (n + 2) a * S - depthQuadraticDefect m a p)
      0 ≤ E ∧ E ≤ J (n + 3) a * S ^ 2 := by
  dsimp only
  intro n a ha p
  let S := squaredGapSum p
  let R (u : ℝ) := depthRemainder m (n + 2) a (u ^ 2)
  let T (u : ℝ) := depthRemainder m (n + 3) a (u ^ 2)
  let C := depthRemainder m (n + 2) a 0
  let k : ℝ := 4 / Real.pi
  have hR : IntegrableOn R (Ioi 0) := integrable_depthRemainder m (n + 1) ha
  have hT : IntegrableOn T (Ioi 0) := integrable_depthRemainder m (n + 2) ha
  have hR0 (u : ℝ) (hu : 0 < u) : 0 ≤ R u :=
    (depthRemainder_bound m (n + 1) ha (sq_pos_of_pos hu)).1
  have hT0 (u : ℝ) (hu : 0 < u) : 0 ≤ T u :=
    (depthRemainder_bound m (n + 2) ha (sq_pos_of_pos hu)).1
  have hS : 0 ≤ S := squaredGapSum_nonneg p
  have hS_R : IntegrableOn (fun u => S * R u) (Ioi 0) := hR.const_mul S
  have hgapR := weighted_spectral_deficit_integrable p hR hR0
  have hprod_eq (u : ℝ) :
      residual p u * R u = S * R u - gapDefect p u * u ^ 2 * R u := by
    unfold residual
    ring
  have hprod : IntegrableOn (fun u => residual p u * R u) (Ioi 0) := by
    have hd := hS_R.sub hgapR
    change IntegrableOn (fun u => S * R u - gapDefect p u * u ^ 2 * R u) (Ioi 0) at hd
    simpa only [hprod_eq] using hd
  have hC := (residual_integrable p).const_mul C
  have hresidual :
      depthRemainderMass m (n + 2) a * S - depthQuadraticDefect m a p =
        k * ∫ u in Ioi (0 : ℝ), residual p u * R u := by
    rw [depthQuadraticDefect_eq_integral m n ha p]
    change (k * ∫ u in Ioi (0 : ℝ), R u) * S -
      k * (∫ u in Ioi (0 : ℝ), gapDefect p u * u ^ 2 * R u) = _
    simp_rw [hprod_eq]
    rw [integral_sub hS_R hgapR, integral_const_mul]
    ring
  have hnext (u : ℝ) :
      C * residual p u - residual p u * R u = residual p u * u ^ 2 * T u := by
    have hd := depthRemainder_difference m (n + 2) ha (sq_nonneg u)
    change C - R u = u ^ 2 * T u at hd
    calc
      _ = residual p u * (C - R u) := by ring
      _ = _ := by rw [hd]; ring
  have hEint : IntegrableOn (fun u => residual p u * u ^ 2 * T u) (Ioi 0) := by
    have hd := hC.sub hprod
    change IntegrableOn (fun u => C * residual p u - residual p u * R u) (Ioi 0) at hd
    simpa only [hnext] using hd
  have hEq :
      C * cubicGapMass p -
          (depthRemainderMass m (n + 2) a * S - depthQuadraticDefect m a p) =
        k * ∫ u in Ioi (0 : ℝ), residual p u * u ^ 2 * T u := by
    rw [hresidual]
    simp_rw [← hnext]
    rw [integral_sub hC hprod, integral_const_mul]
    unfold cubicGapMass
    change C * (k * _) - k * _ = _
    ring
  have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      0 ≤ residual p u * u ^ 2 * T u ∧ residual p u * u ^ 2 * T u ≤ S ^ 2 * T u := by
    have hu0 : 0 < u := hu
    have hb := residual_bounds p hu0
    have hscaled : residual p u * u ^ 2 ≤ S ^ 2 := by
      apply le_trans (mul_le_mul_of_nonneg_right hb.2 (sq_nonneg u))
      have hden : 0 < u ^ 2 + S := add_pos_of_pos_of_nonneg (sq_pos_of_pos hu0) hS
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [mul_nonneg (sq_nonneg S) hS]
    exact ⟨mul_nonneg (mul_nonneg hb.1 (sq_nonneg u)) (hT0 u hu0),
      mul_le_mul_of_nonneg_right hscaled (hT0 u hu0)⟩
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change 0 ≤ C * cubicGapMass p -
      (depthRemainderMass m (n + 2) a * S - depthQuadraticDefect m a p) ∧
    C * cubicGapMass p -
      (depthRemainderMass m (n + 2) a * S - depthQuadraticDefect m a p) ≤
      (k * ∫ u in Ioi (0 : ℝ), T u) * S ^ 2
  rw [hEq]
  refine ⟨mul_nonneg hk (setIntegral_nonneg measurableSet_Ioi (fun u hu => (hpoint u hu).1)), ?_⟩
  have h := setIntegral_mono_on hEint (hT.const_mul (S ^ 2)) measurableSet_Ioi
    (fun u hu => (hpoint u hu).2)
  rw [integral_const_mul] at h
  calc
    _ ≤ k * (S ^ 2 * ∫ u in Ioi (0 : ℝ), T u) := mul_le_mul_of_nonneg_left h hk
    _ = _ := by ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
