/- GID: D5/S3/Analytic/Interpolation/FirstTransitionStability
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/FirstTransitionStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform error in a first-transition survival curve controls the area between the sector-time tails. -/

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Function Topology

noncomputable section

namespace D5.S3.Analytic.Interpolation.FirstTransitionStability

private def step (t x : ℝ) : ℝ :=
  if t < x then 1 else 0

private theorem measurable_step {α : Type*} [MeasurableSpace α] {t x : α → ℝ}
    (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => step (t p) (x p)) :=
  measurable_const.ite (measurableSet_lt ht hx) measurable_const

private theorem step_nonneg (t x : ℝ) : 0 ≤ step t x := by
  unfold step
  split <;> norm_num

private theorem step_le_one (t x : ℝ) : step t x ≤ 1 := by
  unfold step
  split <;> norm_num

private theorem indicator_overlap {b x y : ℝ}
    (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) :
    (∫ t in Icc 0 b, step t x * step t y) = min x y := by
  have hm : min x y ∈ Icc 0 b :=
    ⟨le_min hx.1 hy.1, (min_le_left x y).trans hx.2⟩
  have hEq : (fun t : ℝ => step t x * step t y) =
      (Iio (min x y)).indicator (1 : ℝ → ℝ) := by
    funext t
    by_cases htx : t < x <;> by_cases hty : t < y <;>
      simp [step, htx, hty, lt_min_iff, Set.indicator]
  have hSet : Iio (min x y) ∩ Icc 0 b = Ico 0 (min x y) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.le.trans hm.2⟩
  rw [hEq, integral_indicator_one measurableSet_Iio, Measure.real_def,
    Measure.restrict_apply measurableSet_Iio, hSet, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hm.1]

/-- Probability of a sector time strictly larger than the readout threshold. -/
def tail {a b : ℝ} (μ : Measure (Icc a b)) (t : ℝ) : ℝ :=
  ∫ x, step t x.1 ∂μ

private def stopLoss {a b : ℝ} (μ : Measure (Icc a b)) (t : ℝ) : ℝ :=
  ∫ x, max (x.1 - t) 0 ∂μ

private theorem mixed_energy {a b : ℝ} (ha : 0 ≤ a)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ t in Icc 0 b, tail μ t * tail ν t) =
      ∫ p, min p.1.1 p.2.1 ∂μ.prod ν := by
  let F (t : ℝ) (p : Icc a b × Icc a b) : ℝ :=
    step t p.1.1 * step t p.2.1
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × (Icc a b × Icc a b) =>
      step p.1 p.2.1.1 * step p.1 p.2.2.1)
    exact (measurable_step measurable_fst
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))).mul
      (measurable_step measurable_fst
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) b)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 b)).prod (μ.prod ν)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ (fun p => ?_))
    change ‖step p.1 p.2.1.1 * step p.1 p.2.2.1‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (step_nonneg ..) (step_nonneg ..))]
    exact (mul_le_mul_of_nonneg_right (step_le_one ..) (step_nonneg ..)).trans
      (by simpa only [one_mul] using step_le_one p.1 p.2.2.1)
  calc
    _ = ∫ t in Icc 0 b, (∫ p, F t p ∂μ.prod ν) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      exact (integral_prod_mul (fun x : Icc a b => step t x.1)
        (fun y : Icc a b => step t y.1)).symm
    _ = ∫ p, (∫ t in Icc 0 b, F t p) ∂μ.prod ν :=
      integral_integral_swap hInt
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ (fun p => ?_))
      exact indicator_overlap
        ⟨ha.trans p.1.2.1, p.1.2.2⟩ ⟨ha.trans p.2.2.1, p.2.2.2⟩

private theorem tail_measurable {a b : ℝ}
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ] :
    Measurable (tail μ) := by
  apply StronglyMeasurable.measurable
  exact (measurable_step measurable_fst
    (measurable_subtype_coe.comp measurable_snd)).stronglyMeasurable.integral_prod_right'

private theorem tail_nonneg {a b : ℝ} (μ : Measure (Icc a b)) (t : ℝ) :
    0 ≤ tail μ t :=
  integral_nonneg (fun x => step_nonneg t x.1)

private theorem tail_le {a b : ℝ} (μ : Measure (Icc a b)) [IsFiniteMeasure μ] (t : ℝ) :
    tail μ t ≤ μ.real univ := by
  rw [← show (∫ _x, (1 : ℝ) ∂μ) = μ.real univ by simp]
  exact integral_mono_of_nonneg (ae_of_all _ (fun x => step_nonneg t x.1))
    (integrable_const 1) (ae_of_all _ (fun x => step_le_one t x.1))

private theorem tail_mul_integrable {a b : ℝ}
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IntegrableOn (fun t => tail μ t * tail ν t) (Icc 0 b) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) b)) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine Integrable.of_bound ((tail_measurable μ).mul (tail_measurable ν)).aestronglyMeasurable
    (μ.real univ * ν.real univ) (ae_of_all _ (fun t => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (tail_nonneg μ t) (tail_nonneg ν t))]
  exact mul_le_mul (tail_le μ t) (tail_le ν t) (tail_nonneg ν t) ENNReal.toReal_nonneg

private theorem stopLoss_slice_integrable {a b : ℝ}
    (ν : Measure (Icc a b)) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x : Icc a b => max (x.1 - t) 0) ν := by
  refine Integrable.of_bound (by fun_prop) (max (b - t) 0) (ae_of_all _ (fun x => ?_))
  rw [Real.norm_of_nonneg (le_max_right ..)]
  exact max_le_max (sub_le_sub_right x.2.2 _) le_rfl

private theorem stopLoss_integrable {a b : ℝ}
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x : Icc a b => stopLoss ν x.1) μ := by
  have hj : Integrable (fun p : Icc a b × Icc a b => max (p.2.1 - p.1.1) 0) (μ.prod ν) := by
    refine Integrable.of_bound (by fun_prop) (max (b - a) 0) (ae_of_all _ (fun p => ?_))
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le_max (sub_le_sub p.2.2.2 p.1.2.1) le_rfl
  exact hj.integral_prod_left

private theorem moment_integrable {a b : ℝ} (ha : 0 ≤ a)
    (ν : Measure (Icc a b)) [IsFiniteMeasure ν] :
    Integrable (fun y : Icc a b => y.1) ν := by
  refine Integrable.of_bound (by fun_prop) b (ae_of_all _ (fun y => ?_))
  rw [Real.norm_of_nonneg (ha.trans y.2.1)]
  exact y.2.2

private theorem mixed_energy_stopLoss {a b : ℝ} (ha : 0 ≤ a)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ t in Icc 0 b, tail μ t * tail ν t) =
      μ.real univ * (∫ y, (y : ℝ) ∂ν) - ∫ x, stopLoss ν x.1 ∂μ := by
  have hmin : Integrable (fun p : Icc a b × Icc a b => min p.1.1 p.2.1) (μ.prod ν) := by
    refine Integrable.of_bound (by fun_prop) b (ae_of_all _ (fun p => ?_))
    rw [Real.norm_of_nonneg (le_min (ha.trans p.1.2.1) (ha.trans p.2.2.1))]
    exact (min_le_left ..).trans p.1.2.2
  rw [mixed_energy ha, integral_prod _ hmin]
  have hinner (x : Icc a b) :
      (∫ y, min x.1 y.1 ∂ν) = (∫ y, (y : ℝ) ∂ν) - stopLoss ν x.1 := by
    unfold stopLoss
    rw [← integral_sub (moment_integrable ha ν) (stopLoss_slice_integrable ν x.1)]
    apply integral_congr_ae
    filter_upwards with y
    rcases le_total x.1 y.1 with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  simp_rw [hinner]
  rw [integral_sub (integrable_const _) (stopLoss_integrable μ ν), integral_const, smul_eq_mul]

private theorem centered_energy {a b : ℝ} (ha : 0 ≤ a)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : (∫ y, (y : ℝ) ∂μ) = ∫ y, (y : ℝ) ∂ν) :
    (∫ t in Icc 0 b, (tail μ t - tail ν t)^2) =
      (∫ x, (stopLoss μ x.1 - stopLoss ν x.1) ∂ν) -
      (∫ x, (stopLoss μ x.1 - stopLoss ν x.1) ∂μ) := by
  have hfun : (fun t => (tail μ t - tail ν t)^2) =
      fun t => (tail μ t * tail μ t - tail μ t * tail ν t) -
        (tail ν t * tail μ t - tail ν t * tail ν t) := by
    funext t
    ring
  rw [hfun, integral_sub
    (f := fun t => tail μ t * tail μ t - tail μ t * tail ν t)
    (g := fun t => tail ν t * tail μ t - tail ν t * tail ν t)
    ((tail_mul_integrable μ μ).sub (tail_mul_integrable μ ν))
    ((tail_mul_integrable ν μ).sub (tail_mul_integrable ν ν)),
    integral_sub (tail_mul_integrable μ μ) (tail_mul_integrable μ ν),
    integral_sub (tail_mul_integrable ν μ) (tail_mul_integrable ν ν),
    integral_sub (stopLoss_integrable ν μ) (stopLoss_integrable ν ν),
    integral_sub (stopLoss_integrable μ μ) (stopLoss_integrable μ ν)]
  simp only [mixed_energy_stopLoss ha, hm]
  ring

private def inverseMeasure {a b : ℝ} (μ : Measure (Icc a b)) : Measure (Icc a b) :=
  μ.withDensity (fun x => ENNReal.ofReal (x.1⁻¹))

private theorem inverse_nonneg {a b : ℝ} (ha : 0 < a) (x : Icc a b) :
    0 ≤ x.1⁻¹ :=
  inv_nonneg.mpr (ha.le.trans x.2.1)

private theorem inv_integrable {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ] :
    Integrable (fun x : Icc a b => x.1⁻¹) μ := by
  refine Integrable.of_bound (by fun_prop) a⁻¹ (ae_of_all _ (fun x => ?_))
  rw [Real.norm_of_nonneg (inverse_nonneg ha x)]
  exact (inv_le_inv₀ (ha.trans_le x.2.1) ha).mpr x.2.1

private theorem finite_inverseMeasure {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (inverseMeasure μ) :=
  isFiniteMeasure_withDensity_ofReal (inv_integrable ha μ).hasFiniteIntegral

private theorem integral_inverseMeasure {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) (f : Icc a b → ℝ) :
    (∫ x, f x ∂inverseMeasure μ) = ∫ x, x.1⁻¹ * f x ∂μ := by
  unfold inverseMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  simp_rw [ENNReal.toReal_ofReal (inverse_nonneg ha _), smul_eq_mul]

private theorem weighted_first_moment {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] :
    (∫ x, (x : ℝ) ∂inverseMeasure μ) = 1 := by
  rw [integral_inverseMeasure ha]
  calc
    _ = ∫ _ : Icc a b, (1 : ℝ) ∂μ := by
      apply integral_congr_ae (ae_of_all _ (fun x => ?_))
      exact inv_mul_cancel₀ (ha.trans_le x.2.1).ne'
    _ = 1 := by simp

/-- Survival of the first transition for a phase uniform in its sector time. -/
def survival {a b : ℝ} (μ : Measure (Icc a b)) (t : ℝ) : ℝ :=
  ∫ x, max (1 - t / x.1) 0 ∂μ

private def weightedTail {a b : ℝ} (μ : Measure (Icc a b)) (t : ℝ) : ℝ :=
  ∫ x, x.1⁻¹ * step t x.1 ∂μ

private theorem survival_eq {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) (t : ℝ) :
    stopLoss (inverseMeasure μ) t = survival μ t := by
  unfold stopLoss survival
  rw [integral_inverseMeasure ha]
  apply integral_congr_ae (ae_of_all _ (fun x => ?_))
  have hx : 0 < x.1 := ha.trans_le x.2.1
  rw [mul_max_of_nonneg _ _ (inverse_nonneg ha x), mul_zero]
  congr 1
  field_simp

private theorem survival_energy {a b : ℝ} (ha : 0 < a)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫ t in Icc 0 b, (weightedTail μ t - weightedTail ν t)^2) =
      (∫ x, x.1⁻¹ * (survival μ x.1 - survival ν x.1) ∂ν) -
      (∫ x, x.1⁻¹ * (survival μ x.1 - survival ν x.1) ∂μ) := by
  have := finite_inverseMeasure ha μ
  have := finite_inverseMeasure ha ν
  have h := centered_energy ha.le (inverseMeasure μ) (inverseMeasure ν)
    ((weighted_first_moment ha μ).trans (weighted_first_moment ha ν).symm)
  have htail (q : Measure (Icc a b)) (t : ℝ) :
      tail (inverseMeasure q) t = weightedTail q t :=
    integral_inverseMeasure ha q _
  simpa only [htail, survival_eq ha, integral_inverseMeasure ha] using h

private theorem inverseMeasure_mass_le {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] :
    (inverseMeasure μ).real univ ≤ a⁻¹ := by
  rw [← show (∫ _x, (1 : ℝ) ∂inverseMeasure μ) = (inverseMeasure μ).real univ by simp,
    integral_inverseMeasure ha]
  simp only [mul_one]
  calc
    _ ≤ ∫ _ : Icc a b, a⁻¹ ∂μ := by
      exact integral_mono (inv_integrable ha μ) (integrable_const _)
        (fun x => (inv_le_inv₀ (ha.trans_le x.2.1) ha).mpr x.2.1)
    _ = a⁻¹ := by simp

private theorem survival_energy_le {a b ε : ℝ} (ha : 0 < a) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hobs : ∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc 0 b, (weightedTail μ t - weightedTail ν t)^2) ≤ 2 * ε / a := by
  let μ' := inverseMeasure μ
  let ν' := inverseMeasure ν
  have : IsFiniteMeasure μ' := finite_inverseMeasure ha μ
  have : IsFiniteMeasure ν' := finite_inverseMeasure ha ν
  let δ (x : Icc a b) := stopLoss μ' x.1 - stopLoss ν' x.1
  have hδ (x : Icc a b) : |δ x| ≤ ε := by
    simpa only [δ, μ', ν', survival_eq ha] using hobs x.1 x.2
  have hμi : Integrable δ μ' := (stopLoss_integrable μ' μ').sub (stopLoss_integrable μ' ν')
  have hνi : Integrable δ ν' := (stopLoss_integrable ν' μ').sub (stopLoss_integrable ν' ν')
  have h_upper : (∫ x, δ x ∂ν') ≤ a⁻¹ * ε := by
    apply (integral_mono hνi (integrable_const ε) (fun x => (abs_le.mp (hδ x)).2)).trans
    rw [integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (inverseMeasure_mass_le ha ν) he
  have h_lower : -(a⁻¹ * ε) ≤ ∫ x, δ x ∂μ' := by
    apply le_trans _ (integral_mono (integrable_const (-ε)) hμi
      (fun x => (abs_le.mp (hδ x)).1))
    rw [integral_const, smul_eq_mul, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (inverseMeasure_mass_le ha μ) he
  have hId : (∫ t in Icc 0 b, (weightedTail μ t - weightedTail ν t)^2) =
      (∫ x, δ x ∂ν') - (∫ x, δ x ∂μ') := by
    rw [survival_energy ha]
    simp only [δ, μ', ν', survival_eq ha, integral_inverseMeasure ha]
  rw [hId, div_eq_mul_inv]
  nlinarith

private theorem tail_decomposition {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] (t : ℝ) :
    tail μ t = survival μ t + t * weightedTail μ t := by
  have h1 : Integrable (fun x : Icc a b => max (1 - t / x.1) 0) μ := by
    refine Integrable.congr (f := fun x => x.1⁻¹ * max (x.1 - t) 0)
      ?_ (ae_of_all _ (fun x => ?_))
    · refine Integrable.of_bound (by fun_prop) (a⁻¹ * max (b - t) 0)
        (ae_of_all _ (fun x : Icc a b => ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (inverse_nonneg ha x) (le_max_right ..))]
      exact mul_le_mul ((inv_le_inv₀ (ha.trans_le x.2.1) ha).mpr x.2.1)
        (max_le_max (sub_le_sub_right x.2.2 t) le_rfl) (le_max_right ..) (inv_nonneg.mpr ha.le)
    · show x.1⁻¹ * max (x.1 - t) 0 = max (1 - t / x.1) 0
      rw [mul_max_of_nonneg _ _ (inverse_nonneg ha x), mul_zero]
      congr 1
      field_simp [ne_of_gt (ha.trans_le x.2.1)]
  have h2 : Integrable (fun x : Icc a b => x.1⁻¹ * step t x.1) μ := by
    refine (inv_integrable ha μ).mono' ((by fun_prop : Measurable (fun x : Icc a b => x.1⁻¹)).mul
      (measurable_step measurable_const measurable_subtype_coe)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (inverse_nonneg ha x) (step_nonneg ..))]
    exact mul_le_of_le_one_right (inverse_nonneg ha x) (step_le_one ..)
  unfold tail survival weightedTail
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul t)]
  apply integral_congr_ae (ae_of_all _ (fun x => ?_))
  have hx : 0 < x.1 := ha.trans_le x.2.1
  by_cases ht : t < x.1
  · rw [step, ite_eq_left ht, max_eq_left (by linarith [(div_lt_one hx).mpr ht])]
    field_simp
    ring
  · rw [step, ite_eq_right ht, max_eq_right (by linarith [(one_le_div hx).mpr (le_of_not_gt ht)])]
    ring

/-- Uniform survival error controls the integrated difference of strict upper-tail probabilities. -/
theorem tail_area_le {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hobs : ∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc a b, |tail μ t - tail ν t|) ≤
      (b - a) * ε + b * Real.sqrt (2 * (b - a) * ε / a) := by
  let ρ := volume.restrict (Icc a b)
  have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  let d (t : ℝ) := weightedTail μ t - weightedTail ν t
  let μ' := inverseMeasure μ
  let ν' := inverseMeasure ν
  have : IsFiniteMeasure μ' := finite_inverseMeasure ha μ
  have : IsFiniteMeasure ν' := finite_inverseMeasure ha ν
  have hd : d = fun t => tail μ' t - tail ν' t := by
    funext t
    simp only [d, tail, μ', ν', integral_inverseMeasure ha, weightedTail]
  have hmeas : Measurable (fun t => |d t|) := by
    rw [hd]
    exact continuous_abs.measurable.comp ((tail_measurable μ').sub (tail_measurable ν'))
  have hfull : IntegrableOn (fun t => d t ^ 2) (Icc 0 b) := by
    rw [hd]
    apply Integrable.congr
      (((tail_mul_integrable μ' μ').sub (tail_mul_integrable μ' ν')).sub
        ((tail_mul_integrable ν' μ').sub (tail_mul_integrable ν' ν')))
    filter_upwards with t
    simp only [Pi.sub_apply]
    ring
  have hsmall : Integrable (fun t => d t ^ 2) ρ :=
    hfull.mono_set (Icc_subset_Icc_left ha.le)
  have hLp : MemLp (fun t => |d t|) 2 ρ :=
    (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hsmall)
  have hsq : (∫ t, d t ^ 2 ∂ρ) ≤ 2 * ε / a := by
    refine le_trans (setIntegral_mono_set hfull (ae_of_all _ (fun t => sq_nonneg _)) ?_)
      (survival_energy_le ha he μ ν hobs)
    exact ae_of_all _ (Icc_subset_Icc_left ha.le)
  have hlen : ρ.real univ = b - a := by
    simp [ρ, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hh : (∫ t, |d t| ∂ρ) ≤ Real.sqrt (2 * (b - a) * ε / a) := by
    have hHolder : (2 : ℝ).HolderConjugate 2 := by
      norm_num [Real.holderConjugate_iff]
    have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ρ := memLp_const _
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ρ) hHolder
      (ae_of_all _ (fun t => abs_nonneg (d t))) (ae_of_all _ (fun _ => zero_le_one))
      (by simpa using hLp) (by simpa using hOne)
    simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const,
      smul_eq_mul, hlen, ← Real.sqrt_eq_rpow] at h
    apply h.trans
    rw [← Real.sqrt_mul (integral_nonneg (fun t => sq_nonneg (d t)))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (2 * ε / a) * (b - a) := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hab)
      _ = _ := by ring
  have hnorm : Integrable (fun t => |d t|) ρ := hLp.integrable (by norm_num)
  have hpoint : ∀ᵐ t ∂ρ, |tail μ t - tail ν t| ≤ ε + b * |d t| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with t ht
    have hEq : tail μ t - tail ν t = (survival μ t - survival ν t) + t * d t := by
      rw [tail_decomposition ha μ, tail_decomposition ha ν]
      unfold d
      ring
    rw [hEq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (ha.le.trans ht.1)]
    exact add_le_add (hobs t ht) (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  calc
    _ ≤ ∫ t, ε + b * |d t| ∂ρ := integral_mono_of_nonneg
      (ae_of_all _ (fun _ => abs_nonneg _)) ((integrable_const _).add (hnorm.const_mul b)) hpoint
    _ = (b - a) * ε + b * (∫ t, |d t| ∂ρ) := by
      rw [integral_add (integrable_const _) (hnorm.const_mul b), integral_const_mul,
        integral_const, smul_eq_mul, hlen]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (ha.le.trans hab))

/-- Proper-time ordinate as a function of sector time. -/
def properTime (a β w : ℝ) : ℝ :=
  β * (w^2 - a^2)^(-1/2 : ℝ)

namespace NegativeMoment


private theorem mass_at_most {a b p d M : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (Q : Measure (Icc a b)) [IsFiniteMeasure Q]
    (hpos : ∀ᵐ w ∂Q, a < w.1)
    (hi : Integrable (fun w => (w.1-a)^(-p)) Q)
    (hMoment : (∫ w, (w.1-a)^(-p) ∂Q) ≤ M) :
    Q.real (Subtype.val ⁻¹' Iic (a+d)) ≤ d^p * M := by
  let cut : Set (Icc a b) := Subtype.val ⁻¹' Iic (a+d)
  have hs : MeasurableSet cut := measurable_subtype_coe measurableSet_Iic
  let f (w : Icc a b) := d^p * (w.1-a)^(-p)
  have hf : Integrable f Q := hi.const_mul _
  have hn : ∀ᵐ w ∂Q, 0 ≤ f w := ae_of_all _ fun w =>
    mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg (sub_nonneg.mpr w.2.1) _)
  calc
    _ = ∫ _w in cut, (1:ℝ) ∂Q := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ w in cut, f w ∂Q := by
      apply integral_mono_ae (integrable_const _) hf.restrict
      filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem hs] with w hw hws
      have hwd : w.1 - a ≤ d := sub_le_iff_le_add.mpr (by simpa [cut, add_comm] using hws)
      have hpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hw) hwd (neg_nonpos.mpr hp)
      calc
        _ = d^p * d^(-p) := by
          rw [Real.rpow_neg hd.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hd _).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd.le _)
    _ ≤ ∫ w, f w ∂Q := setIntegral_le_integral hf hn
    _ ≤ _ := by
      rw [show (∫ w, f w ∂Q) = d^p * (∫ w, (w.1-a)^(-p) ∂Q) from integral_const_mul _ _]
      exact mul_le_mul_of_nonneg_left hMoment (Real.rpow_nonneg hd.le _)

end NegativeMoment

namespace EndpointIntegral

private theorem integrable_and_le {L p C : ℝ} (hL : 0 ≤ L) (hp : 1/2 < p)
    (f : ℝ → ℝ) (hf : Measurable f)
    (h : ∀ x ∈ Ioc 0 L, |f x| ≤ C*x^(p-3/2)) :
    IntegrableOn f (Ioc 0 L) ∧
      (∫ x in Ioc 0 L, f x) ≤ C * (L^(p-1/2)/(p-1/2)) := by
  have hp' : -1 < p-3/2 := by linarith
  have hPow : IntegrableOn (fun x => x^(p-3/2)) (Ioc 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (intervalIntegral.intervalIntegrable_rpow' hp')
  have hInt : IntegrableOn (fun x => C*x^(p-3/2)) (Ioc 0 L) := hPow.const_mul _
  have hAE : ∀ᵐ x ∂(volume.restrict (Ioc 0 L)), |f x| ≤ C*x^(p-3/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact h x hx
  have hfi : IntegrableOn f (Ioc 0 L) :=
    hInt.mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hAE)
  refine ⟨hfi, (integral_mono_ae hfi hInt (hAE.mono fun x hx => (le_abs_self _).trans hx)).trans ?_⟩
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hL, integral_rpow (Or.inl hp'),
    show p-3/2+1 = p-1/2 by ring, Real.zero_rpow (by linarith : p-1/2 ≠ 0), sub_zero]

end EndpointIntegral

namespace ProperTimeDerivative

private theorem hasDerivAt_properTime {a β w : ℝ} (ha : 0 < a) (hw : a < w) :
    HasDerivAt (properTime a β) (-(β*w) * (w^2-a^2)^(-3/2 : ℝ)) w := by
  have hsq : 0 < w^2 - a^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hw ha.le (by decide : (2 : ℕ) ≠ 0))
  have hinner : HasDerivAt (fun t : ℝ => t^2 - a^2) (2*w) w := by
    simpa using (((hasDerivAt_id w).pow 2).sub_const (a^2))
  have h := (hinner.rpow_const (p := (-1/2 : ℝ)) (Or.inl hsq.ne')).const_mul β
  unfold properTime
  convert h using 1
  rw [show (-1/2 - 1 : ℝ) = -3/2 by norm_num]
  ring

private theorem norm_deriv_properTime_le {a b β x : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hx : 0 < x) (hb : a+x ≤ b) :
    |deriv (properTime a β) (a+x)| ≤ β*b*((2*a)^(-3/2 : ℝ))*x^(-3/2 : ℝ) := by
  have hax : a < a+x := lt_add_of_pos_right a hx
  rw [(hasDerivAt_properTime ha hax).deriv, abs_mul, abs_neg,
    abs_of_nonneg (mul_nonneg hβ (ha.trans hax).le), show (a+x)^2-a^2 = x*(2*a+x) by ring,
    Real.mul_rpow hx.le (by positivity : 0 ≤ 2*a+x),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (by positivity) _))]
  have hc : (2*a+x)^(-3/2 : ℝ) ≤ (2*a)^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right hx.le) (by norm_num)
  calc
    _ ≤ β*b * (x^(-3/2 : ℝ) * (2*a)^(-3/2 : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hb hβ)
      · exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hx.le _)
      · positivity
      · exact mul_nonneg hβ ((ha.trans hax).le.trans hb)
    _ = _ := by ring

end ProperTimeDerivative

namespace ShellScale

private theorem shell_area_bound {L h d a b M ε p U : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hM : 0 ≤ M) (he : 0 ≤ ε) (hp : 0 ≤ p)
    (hh : 0 < h) (hhL : h ≤ L) (hhd : h ≤ d) (hd : d ≤ 2*h) (hErr : ε ≤ h^p)
    (hU : U ≤ (d-h)*ε + b * Real.sqrt ((d-h) * (ε * (2*ε/a + 6 * (a⁻¹ * (d^p * M)))))) :
    U ≤ (Real.sqrt L + b * Real.sqrt (2/a + 6 * (a⁻¹ * ((2:ℝ)^p * M)))) *
      Real.sqrt ε * h^((p+1)/2) := by
  let C := 2/a + 6 * (a⁻¹ * ((2:ℝ)^p * M))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := hh.le.trans hhL
  have hd0 := hh.le.trans hhd
  have hdp := Real.rpow_le_rpow hd0 hd hp
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.le] at hdp
  have hE : 2*ε/a + 6 * (a⁻¹ * (d^p * M)) ≤ C * h^p := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hErr (by norm_num : (0:ℝ) ≤ 2)) ha.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdp hM) (inv_nonneg.mpr ha.le)
    dsimp [C]
    rw [show (2/a + 6 * (a⁻¹ * (2^p * M))) * h^p =
      (2*h^p)/a + 6 * (a⁻¹ * ((2^p*h^p) * M)) by ring]
    linarith only [h1,h2]
  have hLen : d-h ≤ h := by linarith only [hd]
  have hBase : 0 ≤ ε * (2*ε/a + 6 * (a⁻¹ * (d^p * M))) := by positivity
  have hPow : h^p * h = h^(p+1) := by rw [Real.rpow_add hh, Real.rpow_one]
  have hSqrtE : Real.sqrt ((d-h) * (ε * (2*ε/a + 6 * (a⁻¹ * (d^p * M))))) ≤
      Real.sqrt C * Real.sqrt ε * h^((p+1)/2) := by
    have hbnd := mul_le_mul hLen (mul_le_mul_of_nonneg_left hE he) hBase hh.le
    calc
      _ ≤ Real.sqrt (C * (ε * h^(p+1))) := by
        apply Real.sqrt_le_sqrt
        rw [← hPow]
        convert hbnd using 1
        ring
      _ = _ := by
        rw [Real.sqrt_mul hC, Real.sqrt_mul he, Real.sqrt_eq_rpow (h^(p+1)),
          ← Real.rpow_mul hh.le]
        rw [show (p+1)*(1/2) = (p+1)/2 by ring]
        ring
  have hSq : (h*ε)^2 ≤ L * (ε * h^(p+1)) := by
    rw [← hPow]
    have hq : h*ε ≤ L*h^p :=
      mul_le_mul hhL hErr he hL
    have hm := mul_le_mul_of_nonneg_right hq (mul_nonneg hh.le he)
    convert hm using 1 <;> ring
  have hLin : (d-h)*ε ≤ Real.sqrt L * Real.sqrt ε * h^((p+1)/2) := by
    refine (mul_le_mul_of_nonneg_right hLen he).trans ?_
    convert Real.le_sqrt_of_sq_le hSq using 1
    rw [Real.sqrt_mul hL, Real.sqrt_mul he, Real.sqrt_eq_rpow (h^(p+1)),
      ← Real.rpow_mul hh.le]
    ring_nf
  apply hU.trans
  change _ ≤ (Real.sqrt L + b * Real.sqrt C) * Real.sqrt ε * h^((p+1)/2)
  calc
    _ ≤ Real.sqrt L * Real.sqrt ε * h^((p+1)/2) +
        b * (Real.sqrt C * Real.sqrt ε * h^((p+1)/2)) :=
      add_le_add hLin (mul_le_mul_of_nonneg_left hSqrtE hb)
    _ = _ := by ring

end ShellScale

open Function Topology

namespace DyadicIntegral

private def shell (δ L : ℝ) (n : ℕ) : Set ℝ :=
  Ioc ((2:ℝ)^n*δ) (min ((2:ℝ)^(n+1)*δ) L)

private theorem shell_cover {δ L : ℝ} (hδ : 0 < δ) :
    (⋃ n, shell δ L n) = Ioc δ L := by
  let v (n : ℕ) : ℝ := (2:ℝ)^n*δ
  have hv : Monotone v := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hδ.le
  have hzero : v 0 = δ := by simp [v]
  have htop : Tendsto v atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hδ
  ext x
  constructor
  · rw [mem_iUnion]
    rintro ⟨i, hi⟩
    exact ⟨(hzero.symm ▸ hv (Nat.zero_le i)).trans_lt hi.1, (le_min_iff.mp hi.2).2⟩
  · intro hx
    obtain ⟨N, hN⟩ := (htop.eventually_ge_atTop x).exists
    have hx' : x ∈ Ioc (v 0) (v N) := ⟨by simpa only [hzero] using hx.1, hN⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc N v hx')
    obtain ⟨_, hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, hi.1, le_min hi.2 hx.2⟩

private theorem shells_disjoint {δ L : ℝ} (hδ : 0 < δ) :
    Pairwise (Disjoint on shell δ L) := by
  have hmono : Monotone (fun (i : ℕ) => (2:ℝ)^i*δ) := fun _ _ hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hδ.le
  have h (i j : ℕ) (hij : i < j) : Disjoint (shell δ L i) (shell δ L j) :=
    Ioc_disjoint_Ioc_of_le ((min_le_left ..).trans (hmono hij))
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact h _ _ hij
  · exact (h _ _ hij).symm

private theorem integral_le_geometric {δ L A B C q r s : ℝ} (hδ : 0 < δ)
    (hq : 0 ≤ q) (hql : q < 1) (hr : 0 ≤ r) (hrl : r < 1) (hs : 0 ≤ s) (hsl : s < 1)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc δ L))
    (hShell : ∀ n, (∫ x in shell δ L n, f x) ≤ A*q^n+B*r^n+C*s^n) :
    (∫ x in Ioc δ L, f x) ≤ A/(1-q)+ B/(1-r)+ C/(1-s) := by
  have hsum := hasSum_integral_iUnion (μ := volume) (s := shell δ L) (f := f)
    (fun _ => measurableSet_Ioc) (shells_disjoint hδ) (by rwa [shell_cover hδ])
  rw [shell_cover hδ] at hsum
  have htarget := (((hasSum_geometric_of_lt_one hq hql).mul_left A).add
    ((hasSum_geometric_of_lt_one hr hrl).mul_left B)).add
    ((hasSum_geometric_of_lt_one hs hsl).mul_left C)
  rw [← hsum.tsum_eq]
  simpa only [div_eq_mul_inv, ← htarget.tsum_eq] using
    hsum.summable.tsum_le_tsum hShell htarget.summable

end DyadicIntegral

open Function Topology

namespace CutoffScale

private def cutoff (ε p : ℝ) : ℝ :=
  ε ^ (p + 1)⁻¹

private def rate (ε p : ℝ) : ℝ :=
  ε ^ ((p - 1/2) / (p + 1))

private theorem cutoff_pow {ε p : ℝ} (he : 0 ≤ ε) (hp : 0 ≤ p) :
    cutoff ε p ^ (p+1) = ε := by
  rw [cutoff, ← Real.rpow_mul he, inv_mul_cancel₀ (by positivity), Real.rpow_one]

private theorem error_le_shell_power {ε p h : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hp : 0 ≤ p)
    (hh : cutoff ε p ≤ h) : ε ≤ h^p := by
  have hδ : 0 < cutoff ε p := Real.rpow_pos_of_pos he _
  have hδ₁ : cutoff ε p ≤ 1 :=
    Real.rpow_le_one he.le he₁ (by positivity)
  calc
    ε = cutoff ε p ^ (p+1) := (cutoff_pow he.le hp).symm
    _ ≤ cutoff ε p ^ p := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith)
    _ ≤ _ := Real.rpow_le_rpow hδ.le hh hp

private theorem near_power {ε p : ℝ} (he : 0 ≤ ε) :
    cutoff ε p ^ (p-1/2) = rate ε p := by
  rw [cutoff, ← Real.rpow_mul he, rate, mul_comm (p + 1)⁻¹]
  rfl

private theorem outer_power {ε p : ℝ} (he : 0 < ε) (hp : 0 ≤ p) :
    Real.sqrt ε * cutoff ε p ^ (p / 2 - 1) = rate ε p := by
  rw [Real.sqrt_eq_rpow, cutoff, ← Real.rpow_mul he.le, ← Real.rpow_add he, rate]
  congr 1
  field_simp
  ring

end CutoffScale

private abbrev stop (w t : ℝ) : ℝ := max (w - t) 0

private theorem stop_cut {l r w : ℝ} (hlr : l ≤ r) :
    stop w l - stop w r = stop (min w r) l := by
  unfold stop
  rcases le_total w r with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (hlr.trans h)), max_eq_left (sub_nonneg.mpr hlr)]
    ring

private theorem local_min_kernel {l r w x : ℝ} (hlr : l ≤ r) :
    stop (min (min w x) r) l =
      stop w l * step l x - stop w r * step r x -
        (Ioc l r).indicator (fun x => stop w x) x := by
  by_cases hleft : l < x
  · by_cases hright : r < x
    · have hmin : min (min w x) r = min w r := by
        rw [min_assoc, min_eq_right hright.le]
      rw [hmin, step, ite_eq_left hleft, step, ite_eq_left hright,
        indicator_of_notMem (by exact fun h => hright.not_ge h.2), mul_one, mul_one, sub_zero,
        stop_cut hlr]
    · have hxr : x ≤ r := le_of_not_gt hright
      have hmin : min (min w x) r = min w x := min_eq_left ((min_le_right w x).trans hxr)
      rw [hmin, step, ite_eq_left hleft, step, ite_eq_right hright,
        indicator_of_mem (show x ∈ Ioc l r from ⟨hleft, hxr⟩), mul_one, mul_zero, sub_zero,
        stop_cut hleft.le]
  · have hxl : x ≤ l := le_of_not_gt hleft
    have hxr := hxl.trans hlr
    have hmin : min (min w x) r ≤ l := (min_le_left ..).trans ((min_le_right ..).trans hxl)
    rw [step, ite_eq_right hleft, step, ite_eq_right hxr.not_gt,
      indicator_of_notMem (by exact fun h => hleft h.1), mul_zero, mul_zero, sub_self, sub_zero,
      stop, max_eq_right (sub_nonpos.mpr hmin)]

private theorem local_indicator_overlap {l r w x : ℝ} :
    (∫ t in Icc l r, step t w * step t x) = stop (min (min w x) r) l := by
  let z := min w x
  have hfun : (fun t : ℝ => step t w * step t x) = (Iio z).indicator (1 : ℝ → ℝ) := by
    funext t
    by_cases hw : t < w <;> by_cases hx : t < x <;> simp [step, z, hw, hx, lt_min_iff, Set.indicator]
  rw [hfun, integral_indicator_one measurableSet_Iio, Measure.real_def,
    Measure.restrict_apply measurableSet_Iio]
  by_cases hz : z ≤ r
  · have hset : Iio z ∩ Icc l r = Ico l z := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hz⟩⟩
    rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal', stop, min_eq_left hz]
  · have hzr : r < z := lt_of_not_ge hz
    have hset : Iio z ∩ Icc l r = Icc l r := by
      ext t
      exact ⟨And.right, fun h => ⟨lt_of_le_of_lt h.2 hzr, h⟩⟩
    rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal', stop, min_eq_right hzr.le]

private theorem mixed_tail_kernel {a b l r : ℝ}
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ t in Icc l r, tail μ t * tail ν t) =
      ∫ p, stop (min (min p.1.1 p.2.1) r) l ∂μ.prod ν := by
  let F (t : ℝ) (p : Icc a b × Icc a b) : ℝ :=
    step t p.1.1 * step t p.2.1
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × (Icc a b × Icc a b) =>
      step p.1 p.2.1.1 * step p.1 p.2.2.1)
    exact (measurable_step measurable_fst
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))).mul
      (measurable_step measurable_fst
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  have : IsFiniteMeasure (volume.restrict (Icc l r)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict (Icc l r)).prod (μ.prod ν)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ (fun p => ?_))
    change ‖step p.1 p.2.1.1 * step p.1 p.2.2.1‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (step_nonneg ..) (step_nonneg ..))]
    exact (mul_le_mul_of_nonneg_right (step_le_one ..) (step_nonneg ..)).trans
      (by simpa only [one_mul] using step_le_one p.1 p.2.2.1)
  calc
    _ = ∫ t in Icc l r, (∫ p, F t p ∂μ.prod ν) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      exact (integral_prod_mul (fun x : Icc a b => step t x.1)
        (fun y : Icc a b => step t y.1)).symm
    _ = ∫ p, (∫ t in Icc l r, F t p) ∂μ.prod ν :=
      integral_integral_swap hInt
    _ = _ := integral_congr_ae (ae_of_all _ (fun _ => local_indicator_overlap))

private theorem step_integrable {a b : ℝ} (μ : Measure (Icc a b)) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x => step t x.1) μ := by
  refine Integrable.of_bound (measurable_step measurable_const
    measurable_subtype_coe).aestronglyMeasurable 1 (ae_of_all _ (fun x => ?_))
  rw [Real.norm_of_nonneg (step_nonneg ..)]
  exact step_le_one ..

private theorem mixed_local_energy {a b l r : ℝ} (hlr : l ≤ r)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ t in Icc l r, tail μ t * tail ν t) =
      stopLoss μ l * tail ν l - stopLoss μ r * tail ν r -
        ∫ x in (Subtype.val ⁻¹' Ioc l r), stopLoss μ x.1 ∂ν := by
  have hj : Integrable (fun p : Icc a b × Icc a b => stop (min (min p.1.1 p.2.1) r) l)
      (μ.prod ν) := by
    refine Integrable.of_bound (by unfold stop; fun_prop) (max (r - l) 0)
      (ae_of_all _ (fun p => ?_))
    unfold stop
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le_max (sub_le_sub_right (min_le_right ..) _) le_rfl
  rw [mixed_tail_kernel, integral_prod_symm _ hj]
  have inner (x : Icc a b) :
      (∫ w : Icc a b, stop (min (min w.1 x.1) r) l ∂μ) =
        stopLoss μ l * step l x.1 - stopLoss μ r * step r x.1 -
          (Subtype.val ⁻¹' Ioc l r).indicator (fun x => stopLoss μ x.1) x := by
    have hEq (w : Icc a b) :
        stop (min (min w.1 x.1) r) l = stop w.1 l * step l x.1 - stop w.1 r * step r x.1 -
          (Subtype.val ⁻¹' Ioc l r).indicator (fun x => stop w.1 x.1) x :=
      local_min_kernel hlr
    simp_rw [hEq]
    have h0 : Integrable (fun w : Icc a b =>
        (Subtype.val ⁻¹' Ioc l r).indicator (fun x => stop w.1 x.1) x) μ := by
      by_cases hx : x ∈ Subtype.val ⁻¹' Ioc l r
      · simpa only [indicator_of_mem hx] using stopLoss_slice_integrable μ x.1
      · simpa only [indicator_of_notMem hx] using (integrable_const (μ := μ) (0 : ℝ))
    rw [integral_sub
      (f := fun w : Icc a b => stop w.1 l * step l x.1 - stop w.1 r * step r x.1)
      ((stopLoss_slice_integrable μ l).mul_const _ |>.sub ((stopLoss_slice_integrable μ r).mul_const _)) h0,
      integral_sub ((stopLoss_slice_integrable μ l).mul_const _) ((stopLoss_slice_integrable μ r).mul_const _),
      integral_mul_const, integral_mul_const]
    by_cases hx : x ∈ Subtype.val ⁻¹' Ioc l r
    · simp only [indicator_of_mem hx, stopLoss]
    · simp only [indicator_of_notMem hx, integral_zero, stopLoss]
  simp_rw [inner]
  have hs : MeasurableSet (Subtype.val ⁻¹' Ioc l r : Set (Icc a b)) :=
    measurable_subtype_coe measurableSet_Ioc
  rw [integral_sub
    (f := fun x : Icc a b => stopLoss μ l * step l x.1 - stopLoss μ r * step r x.1)
    ((step_integrable ν l).const_mul _ |>.sub ((step_integrable ν r).const_mul _))
    ((stopLoss_integrable ν μ).indicator hs),
    integral_sub ((step_integrable ν l).const_mul _) ((step_integrable ν r).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hs]
  rfl


private theorem local_tail_mul_integrable {a b l r : ℝ}
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IntegrableOn (fun t => tail μ t * tail ν t) (Icc l r) := by
  have : IsFiniteMeasure (volume.restrict (Icc l r)) := ⟨by simp [Real.volume_Icc]⟩
  have bounds (q : Measure (Icc a b)) [IsFiniteMeasure q] (t : ℝ) :
      0 ≤ tail q t ∧ tail q t ≤ q.real univ := by
    refine ⟨integral_nonneg (fun x => step_nonneg t x.1), ?_⟩
    rw [← show (∫ _x, (1 : ℝ) ∂q) = q.real univ by simp]
    exact integral_mono (step_integrable q t) (integrable_const 1) (fun x => step_le_one t x.1)
  refine Integrable.of_bound ((tail_measurable μ).mul (tail_measurable ν)).aestronglyMeasurable
    (μ.real univ * ν.real univ) (ae_of_all _ (fun t => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (bounds μ t).1 (bounds ν t).1)]
  exact mul_le_mul (bounds μ t).2 (bounds ν t).2 (bounds ν t).1 ENNReal.toReal_nonneg

private theorem local_energy {a b l r : ℝ} (hlr : l ≤ r)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ t in Icc l r, (tail μ t - tail ν t)^2) =
      (stopLoss μ l - stopLoss ν l) * (tail μ l - tail ν l) -
        (stopLoss μ r - stopLoss ν r) * (tail μ r - tail ν r) -
        ((∫ x in (Subtype.val ⁻¹' Ioc l r), (stopLoss μ x.1 - stopLoss ν x.1) ∂μ) -
          (∫ x in (Subtype.val ⁻¹' Ioc l r), (stopLoss μ x.1 - stopLoss ν x.1) ∂ν)) := by
  have hfun : (fun t => (tail μ t - tail ν t)^2) =
      fun t => (tail μ t * tail μ t - tail μ t * tail ν t) -
        (tail ν t * tail μ t - tail ν t * tail ν t) := by
    funext t
    ring
  rw [hfun, integral_sub
    (f := fun t => tail μ t * tail μ t - tail μ t * tail ν t)
    (g := fun t => tail ν t * tail μ t - tail ν t * tail ν t)
    ((local_tail_mul_integrable μ μ).sub (local_tail_mul_integrable μ ν))
    ((local_tail_mul_integrable ν μ).sub (local_tail_mul_integrable ν ν)),
    integral_sub (local_tail_mul_integrable μ μ) (local_tail_mul_integrable μ ν),
    integral_sub (local_tail_mul_integrable ν μ) (local_tail_mul_integrable ν ν),
    integral_sub (stopLoss_integrable μ μ).integrableOn (stopLoss_integrable μ ν).integrableOn,
    integral_sub (stopLoss_integrable ν μ).integrableOn (stopLoss_integrable ν ν).integrableOn]
  simp only [mixed_local_energy hlr]
  ring




private theorem local_energy_le {a b l r ε : ℝ} (hlr : l ≤ r)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hObs : ∀ t ∈ Icc l r, |stopLoss μ t - stopLoss ν t| ≤ ε) :
    (∫ t in Icc l r, (tail μ t - tail ν t)^2) ≤
      ε * (|tail μ l - tail ν l| + |tail μ r - tail ν r| +
        μ.real (Subtype.val ⁻¹' Ioc l r) + ν.real (Subtype.val ⁻¹' Ioc l r)) := by
  let cut : Set (Icc a b) := Subtype.val ⁻¹' Ioc l r
  let D (t : ℝ) := stopLoss μ t - stopLoss ν t
  have hCut : MeasurableSet cut := measurable_subtype_coe measurableSet_Ioc
  have hInt (q : Measure (Icc a b)) [IsFiniteMeasure q] :
      |∫ x in cut, D x.1 ∂q| ≤ ε * q.real cut := by
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ _x in cut, ε ∂q := by
        refine integral_mono_ae ((stopLoss_integrable q μ).sub
          (stopLoss_integrable q ν)).abs.restrict (integrable_const _) ?_
        filter_upwards [ae_restrict_mem hCut] with x hx
        exact hObs x.1 ⟨hx.1.le, hx.2⟩
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hL : D l * (tail μ l - tail ν l) ≤ ε * |tail μ l - tail ν l| := by
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hObs l ⟨le_rfl, hlr⟩) (abs_nonneg _))
  have hR : -(D r * (tail μ r - tail ν r)) ≤ ε * |tail μ r - tail ν r| := by
    exact (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hObs r ⟨hlr, le_rfl⟩) (abs_nonneg _))
  have hμ := (neg_le_abs _).trans (hInt μ)
  have hν := (le_abs_self _).trans (hInt ν)
  rw [local_energy hlr]
  change D l * (tail μ l - tail ν l) - D r * (tail μ r - tail ν r) -
    ((∫ x in cut, D x.1 ∂μ) - (∫ x in cut, D x.1 ∂ν)) ≤ _
  linarith only [hL, hR, hμ, hν]



private theorem local_abs_tail_le {a b l r E : ℝ} (hlr : l ≤ r)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hEnergy : (∫ t in Icc l r, (tail μ t - tail ν t)^2) ≤ E) :
    (∫ t in Icc l r, |tail μ t - tail ν t|) ≤ Real.sqrt ((r-l) * E) := by
  let ρ := volume.restrict (Icc l r)
  have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  let d (t : ℝ) := tail μ t - tail ν t
  have hMeas : Measurable (fun t => |d t|) :=
    continuous_abs.measurable.comp ((tail_measurable μ).sub (tail_measurable ν))
  have hSq : Integrable (fun t => d t ^ 2) ρ := by
    apply Integrable.congr
      (((local_tail_mul_integrable μ μ).sub (local_tail_mul_integrable μ ν)).sub
        ((local_tail_mul_integrable ν μ).sub (local_tail_mul_integrable ν ν)))
    filter_upwards with t
    simp only [Pi.sub_apply, d]
    ring
  have hLp : MemLp (fun t => |d t|) 2 ρ :=
    (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hSq)
  have hLen : ρ.real univ = r-l := by
    simp [ρ, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  have hHolder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ρ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ρ) hHolder
    (ae_of_all _ (fun t => abs_nonneg (d t))) (ae_of_all _ (fun _ => zero_le_one))
    (by simpa using hLp) (by simpa using hOne)
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const,
    smul_eq_mul, hLen, ← Real.sqrt_eq_rpow] at h
  apply h.trans
  rw [← Real.sqrt_mul (integral_nonneg (fun t => sq_nonneg (d t))), mul_comm]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEnergy (sub_nonneg.mpr hlr))

private theorem upper_tail_eq {a b : ℝ} (μ : Measure (Icc a b)) (t : ℝ) :
    tail μ t = μ.real (Subtype.val ⁻¹' Ioi t) := by
  have h (x : Icc a b) :
      step t x.1 = (Subtype.val ⁻¹' Ioi t).indicator (1 : Icc a b → ℝ) x := by
    by_cases hx : t < x.1
    · rw [indicator_of_mem (show x ∈ Subtype.val ⁻¹' Ioi t from hx)]
      simp [step, hx]
    · rw [indicator_of_notMem (show x ∉ Subtype.val ⁻¹' Ioi t from hx)]
      simp [step, hx]
  simp_rw [tail, h, integral_indicator_one (measurable_subtype_coe measurableSet_Ioi)]

private theorem centered_mass_bound {a b ε : ℝ} (ha : 0 < a)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMean : (∫ x, (x.1 : ℝ) ∂μ) = ∫ x, (x.1 : ℝ) ∂ν)
    (hObs : |stopLoss μ a - stopLoss ν a| ≤ ε) :
    |μ.real univ - ν.real univ| ≤ ε / a := by
  have excess_at_left (q : Measure (Icc a b)) [IsFiniteMeasure q] :
      stopLoss q a = (∫ x, (x.1 : ℝ) ∂q) - a * q.real univ := by
    have hInt := moment_integrable ha.le q
    have hStop (x : Icc a b) : max (x.1 - a) 0 = x.1 - a :=
      max_eq_left (sub_nonneg.mpr x.2.1)
    simp_rw [stopLoss, hStop]
    rw [integral_sub hInt (integrable_const a), integral_const, smul_eq_mul, mul_comm a]
  have h : stopLoss μ a - stopLoss ν a = -(a * (μ.real univ - ν.real univ)) := by
    rw [excess_at_left, excess_at_left, hMean]
    ring
  rw [h, abs_neg, abs_mul, abs_of_pos ha] at hObs
  exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hObs)



private theorem upper_tail_mass_split {a b : ℝ}
    (q : Measure (Icc a b)) [IsFiniteMeasure q] (t : ℝ) :
    tail q t = q.real univ - q.real (Subtype.val ⁻¹' Iic t) := by
  rw [upper_tail_eq, ← measureReal_compl (measurable_subtype_coe (t := Iic t) measurableSet_Iic)]
  congr 2
  ext x
  exact (not_le (a := x.1) (b := t)).symm

private theorem centered_tail_bound {a b t B : ℝ}
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMass : |μ.real univ - ν.real univ| ≤ B) :
    |tail μ t - tail ν t| ≤ B + μ.real (Subtype.val ⁻¹' Iic t) +
      ν.real (Subtype.val ⁻¹' Iic t) := by
  rw [upper_tail_mass_split, upper_tail_mass_split, sub_sub_sub_comm, sub_eq_add_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg]
  have h := abs_sub_le (μ.real (Subtype.val ⁻¹' Iic t)) 0
    (ν.real (Subtype.val ⁻¹' Iic t))
  rw [sub_zero, zero_sub, abs_neg,
    abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg] at h
  linarith only [h, hMass]

private theorem centered_shell_abs_tail_le {a b l r ε M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMean : (∫ x, (x.1 : ℝ) ∂μ) = ∫ x, (x.1 : ℝ) ∂ν)
    (hObs : ∀ t ∈ Icc a b, |stopLoss μ t - stopLoss ν t| ≤ ε)
    (hLow : μ.real (Subtype.val ⁻¹' Iic r) + ν.real (Subtype.val ⁻¹' Iic r) ≤ M) :
    (∫ t in Icc l r, |tail μ t - tail ν t|) ≤
      Real.sqrt ((r-l) * (ε * (2 * ε / a + 3 * M))) := by
  have hMass := centered_mass_bound ha μ ν hMean (hObs a ⟨le_rfl, hab⟩)
  have hL := centered_tail_bound (t := l) μ ν hMass
  have hR := centered_tail_bound (t := r) μ ν hMass
  have hμL : μ.real (Subtype.val ⁻¹' Iic l) ≤ μ.real (Subtype.val ⁻¹' Iic r) :=
    measureReal_mono (preimage_mono (Iic_subset_Iic.mpr hlr))
  have hνL : ν.real (Subtype.val ⁻¹' Iic l) ≤ ν.real (Subtype.val ⁻¹' Iic r) :=
    measureReal_mono (preimage_mono (Iic_subset_Iic.mpr hlr))
  have hμC : μ.real (Subtype.val ⁻¹' Ioc l r) ≤ μ.real (Subtype.val ⁻¹' Iic r) :=
    measureReal_mono (preimage_mono Ioc_subset_Iic_self)
  have hνC : ν.real (Subtype.val ⁻¹' Ioc l r) ≤ ν.real (Subtype.val ⁻¹' Iic r) :=
    measureReal_mono (preimage_mono Ioc_subset_Iic_self)
  apply local_abs_tail_le hlr μ ν
  refine (local_energy_le hlr μ ν (fun t ht => hObs t ⟨hal.trans ht.1, ht.2.trans hrb⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ he
  rw [mul_div_assoc]
  linarith only [hL, hR, hμL, hνL, hμC, hνC, hLow]



private theorem inverse_measure_cut_le {a b : ℝ} (ha : 0 < a)
    (Q : Measure (Icc a b)) [IsFiniteMeasure Q] {s : Set (Icc a b)}
    (hs : MeasurableSet s) :
    (inverseMeasure Q).real s ≤ a⁻¹ * Q.real s := by
  let oneOn := s.indicator (1 : Icc a b → ℝ)
  rw [← integral_indicator_one (μ := inverseMeasure Q) hs, integral_inverseMeasure ha,
    ← integral_indicator_one (μ := Q) hs, ← integral_const_mul]
  change (∫ x, x.1⁻¹ * oneOn x ∂Q) ≤ ∫ x, a⁻¹ * oneOn x ∂Q
  have hOn : Measurable oneOn := measurable_const.indicator hs
  have hBounds (x : Icc a b) : 0 ≤ oneOn x ∧ oneOn x ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [oneOn, hx]
  have hi : Integrable (fun x => x.1⁻¹ * oneOn x) Q := by
    refine Integrable.of_bound ((by fun_prop : Measurable (fun x : Icc a b => x.1⁻¹)).mul
      hOn).aestronglyMeasurable a⁻¹ (ae_of_all _ (fun x => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (inverse_nonneg ha x) (hBounds x).1)]
    exact (mul_le_of_le_one_right (inverse_nonneg ha x) (hBounds x).2).trans
      ((inv_le_inv₀ (ha.trans_le x.2.1) ha).mpr x.2.1)
  apply integral_mono hi ((integrable_const 1 |>.indicator hs).const_mul _)
  intro x
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (ha.trans_le x.2.1) ha).mpr x.2.1)
    (hBounds x).1

private theorem weightedTail_eq_tail_inverse {a b : ℝ} (ha : 0 < a)
    (Q : Measure (Icc a b)) (t : ℝ) :
    weightedTail Q t = tail (inverseMeasure Q) t :=
  (integral_inverseMeasure ha Q _).symm

private theorem survival_shell_tail_le {a b l d ε M p : ℝ} (ha : 0 < a)
    (hal : a ≤ l) (hld : l ≤ a+d) (hdb : a+d ≤ b) (hd : 0 < d)
    (he : 0 ≤ ε) (hp : 0 ≤ p)
    (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hObs : ∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε)
    (hPos₁ : ∀ᵐ w ∂Q₁, a < w.1) (hPos₂ : ∀ᵐ w ∂Q₂, a < w.1)
    (hi₁ : Integrable (fun w => (w.1-a)^(-p)) Q₁)
    (hi₂ : Integrable (fun w => (w.1-a)^(-p)) Q₂)
    (hM₁ : (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M)
    (hM₂ : (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M) :
    (∫ t in Icc l (a+d), |weightedTail Q₁ t - weightedTail Q₂ t|) ≤
      Real.sqrt (((a+d)-l) * (ε * (2 * ε / a + 6 * (a⁻¹ * (d^p * M))))) := by
  let S : Set (Icc a b) := Subtype.val ⁻¹' Iic (a+d)
  have hS : MeasurableSet S := measurable_subtype_coe measurableSet_Iic
  have hF₁ := (inverse_measure_cut_le ha Q₁ hS).trans
    (mul_le_mul_of_nonneg_left (NegativeMoment.mass_at_most hd hp Q₁ hPos₁ hi₁ hM₁)
      (inv_nonneg.mpr ha.le))
  have hF₂ := (inverse_measure_cut_le ha Q₂ hS).trans
    (mul_le_mul_of_nonneg_left (NegativeMoment.mass_at_most hd hp Q₂ hPos₂ hi₂ hM₂)
      (inv_nonneg.mpr ha.le))
  have hF : (inverseMeasure Q₁).real S + (inverseMeasure Q₂).real S ≤
      2 * (a⁻¹ * (d^p * M)) := by linarith only [hF₁, hF₂]
  let _ := finite_inverseMeasure ha Q₁
  let _ := finite_inverseMeasure ha Q₂
  have hMean := (weighted_first_moment ha Q₁).trans (weighted_first_moment ha Q₂).symm
  have h := centered_shell_abs_tail_le ha (hal.trans (hld.trans hdb)) hal hld hdb he
    (inverseMeasure Q₁) (inverseMeasure Q₂) hMean
      (by simpa only [survival_eq ha] using hObs) hF
  simp_rw [weightedTail_eq_tail_inverse ha]
  refine h.trans ?_
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hld)
  apply mul_le_mul_of_nonneg_left _ he
  linarith

private theorem tail_mul_abs_integrable {a b l r : ℝ}
    (Q₁ Q₂ : Measure (Icc a b)) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] :
    IntegrableOn (fun t => |tail Q₁ t - tail Q₂ t|) (Icc l r) := by
  have : IsFiniteMeasure (volume.restrict (Icc l r)) := ⟨by simp [Real.volume_Icc]⟩
  refine Integrable.of_bound (continuous_abs.measurable.comp ((tail_measurable Q₁).sub (tail_measurable Q₂))).aestronglyMeasurable
    (Q₁.real univ + Q₂.real univ) (ae_of_all _ (fun t => ?_))
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact (abs_sub_le _ 0 _).trans (by
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (tail_nonneg Q₁ t),
      abs_of_nonneg (tail_nonneg Q₂ t)]
    exact add_le_add (tail_le Q₁ t) (tail_le Q₂ t))

private theorem sector_tail_shell_le {a b l d ε M p : ℝ} (ha : 0 < a)
    (hal : a ≤ l) (hld : l ≤ a+d) (hdb : a+d ≤ b) (hd : 0 < d)
    (he : 0 ≤ ε) (hp : 0 ≤ p)
    (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hObs : ∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε)
    (hPos₁ : ∀ᵐ w ∂Q₁, a < w.1) (hPos₂ : ∀ᵐ w ∂Q₂, a < w.1)
    (hi₁ : Integrable (fun w => (w.1-a)^(-p)) Q₁)
    (hi₂ : Integrable (fun w => (w.1-a)^(-p)) Q₂)
    (hM₁ : (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M)
    (hM₂ : (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M) :
    (∫ t in Icc l (a+d), |tail Q₁ t - tail Q₂ t|) ≤
      ((a+d)-l) * ε + b * Real.sqrt (((a+d)-l) * (ε * (2 * ε / a + 6 * (a⁻¹ * (d^p * M))))) := by
  let ρ := volume.restrict (Icc l (a+d))
  have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  let H (t : ℝ) := |weightedTail Q₁ t - weightedTail Q₂ t|
  have hInt : Integrable H ρ := by
    let _ := finite_inverseMeasure ha Q₁
    let _ := finite_inverseMeasure ha Q₂
    simpa only [H, ρ, IntegrableOn, weightedTail_eq_tail_inverse ha] using
      (tail_mul_abs_integrable (l := l) (r := a+d) (inverseMeasure Q₁) (inverseMeasure Q₂))
  have hb := (ha.trans_le (hal.trans (hld.trans hdb))).le
  have hpt : ∀ᵐ t ∂ρ, |tail Q₁ t - tail Q₂ t| ≤ ε + b * H t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with t ht
    have hEq : tail Q₁ t - tail Q₂ t = (survival Q₁ t - survival Q₂ t) +
        t * (weightedTail Q₁ t - weightedTail Q₂ t) := by
      rw [tail_decomposition ha Q₁, tail_decomposition ha Q₂]
      ring
    rw [hEq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (ha.le.trans (hal.trans ht.1))]
    exact add_le_add (hObs t ⟨hal.trans ht.1, ht.2.trans hdb⟩)
      (mul_le_mul_of_nonneg_right (ht.2.trans hdb) (abs_nonneg _))
  calc
    _ ≤ ∫ t, ε + b * H t ∂ρ :=
      integral_mono_ae (tail_mul_abs_integrable Q₁ Q₂)
        ((integrable_const _).add (hInt.const_mul b)) hpt
    _ = ((a+d)-l) * ε + b * (∫ t, H t ∂ρ) := by
      rw [integral_add (integrable_const _) (hInt.const_mul b), integral_const_mul,
        integral_const, smul_eq_mul]
      simp [ρ, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hld)]
    _ ≤ _ := add_le_add le_rfl <| mul_le_mul_of_nonneg_left
      (survival_shell_tail_le ha hal hld hdb hd he hp Q₁ Q₂ hObs
        hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂) hb

/-- Tail difference weighted by the proper-time Jacobian at offset x from a. -/
def properTimeTailDistanceDensity {a b : ℝ} (β : ℝ)
    (Q₁ Q₂ : Measure (Icc a b)) (x : ℝ) : ℝ :=
  |tail Q₁ (a+x) - tail Q₂ (a+x)| *
    |deriv (properTime a β) (a+x)|

private theorem properTimeTailDistanceDensity_measurable {a b β : ℝ}
    (Q₁ Q₂ : Measure (Icc a b)) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] :
    Measurable (properTimeTailDistanceDensity β Q₁ Q₂) := by
  have shift : Measurable (fun x : ℝ => a+x) := by fun_prop
  exact (continuous_abs.measurable.comp (((tail_measurable Q₁).sub (tail_measurable Q₂)).comp shift)).mul
    (continuous_abs.measurable.comp ((measurable_deriv (properTime a β)).comp shift))

private theorem near_proper_time_bound {a b β δ M p : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδL : δ ≤ b-a) (hp : 1/2 < p)
    (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hPos₁ : ∀ᵐ w ∂Q₁, a < w.1) (hPos₂ : ∀ᵐ w ∂Q₂, a < w.1)
    (hi₁ : Integrable (fun w => (w.1-a)^(-p)) Q₁) (hi₂ : Integrable (fun w => (w.1-a)^(-p)) Q₂)
    (hM₁ : (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M)
    (hM₂ : (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M) :
    IntegrableOn (properTimeTailDistanceDensity β Q₁ Q₂) (Ioc 0 δ) ∧
      (∫ x in Ioc 0 δ, properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
        (2*M*(β*b*((2*a)^(-3/2:ℝ)))) * (δ^(p-1/2)/(p-1/2)) := by
  apply EndpointIntegral.integrable_and_le hδ hp _ (properTimeTailDistanceDensity_measurable Q₁ Q₂)
  intro x hx
  have hx0 : 0 < x := hx.1
  have hxb : a+x ≤ b := by linarith [hx.2]
  have hMass : |Q₁.real univ - Q₂.real univ| ≤ 0 := by
    simp [Measure.real_def]
  have hT := centered_tail_bound (t := a+x) Q₁ Q₂ hMass
  have hQ₁ := NegativeMoment.mass_at_most hx.1 (by linarith : 0 ≤ p) Q₁ hPos₁ hi₁ hM₁
  have hQ₂ := NegativeMoment.mass_at_most hx.1 (by linarith : 0 ≤ p) Q₂ hPos₂ hi₂ hM₂
  have hΓ := ProperTimeDerivative.norm_deriv_properTime_le ha hβ hx.1 hxb
  rw [properTimeTailDistanceDensity, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc
    _ ≤ (2*x^p*M) * (β*b*((2*a)^(-3/2:ℝ))*x^(-3/2:ℝ)) := by
      apply mul_le_mul (by linarith only [hT, hQ₁, hQ₂]) hΓ (abs_nonneg _)
      exact (abs_nonneg _).trans (by linarith only [hT, hQ₁, hQ₂])
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hx.1]; ring

private theorem proper_time_shell_bound {a b β h d ε M p : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) (hh : 0 < h) (hhd : h ≤ d) (hd : d ≤ 2*h) (hdL : d ≤ b-a)
    (he : 0 ≤ ε) (hp : 1/2 < p) (hM : 0 ≤ M) (hErr : ε ≤ h^p)
    (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hObs : ∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε)
    (hPos₁ : ∀ᵐ w ∂Q₁, a < w.1) (hPos₂ : ∀ᵐ w ∂Q₂, a < w.1)
    (hi₁ : Integrable (fun w => (w.1-a)^(-p)) Q₁) (hi₂ : Integrable (fun w => (w.1-a)^(-p)) Q₂)
    (hM₁ : (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M)
    (hM₂ : (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M)
    (hf : IntegrableOn (properTimeTailDistanceDensity β Q₁ Q₂) (Ioc 0 (b-a))) :
    (∫ x in Ioc h d, properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
      (β*b*((2*a)^(-3/2:ℝ))) *
        (Real.sqrt (b-a) + b * Real.sqrt (2/a + 6 * (a⁻¹ * ((2:ℝ)^p * M)))) *
      Real.sqrt ε * h^(p/2-1) := by
  let C := β*b*((2*a)^(-3/2:ℝ))
  let G := Real.sqrt (b-a) + b * Real.sqrt (2/a + 6 * (a⁻¹ * ((2:ℝ)^p * M)))
  have hb : 0 ≤ b := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F := fun t : ℝ => |tail Q₁ t - tail Q₂ t|
  have hShift : (∫ x in Ioc h d, F (a+x)) = ∫ t in Icc (a+h) (a+d), F t := by
    rw [← intervalIntegral.integral_of_le hhd, intervalIntegral.integral_comp_add_left,
      intervalIntegral.integral_of_le (show a+h ≤ a+d by linarith only [hhd]), integral_Icc_eq_integral_Ioc]
  have hU : (∫ t in Icc (a+h) (a+d), F t) ≤
      (d-h)*ε + b * Real.sqrt ((d-h) * (ε * (2*ε/a + 6 * (a⁻¹ * (d^p * M))))) := by
    have h0 := sector_tail_shell_le ha (le_add_of_nonneg_right hh.le) (show a+h ≤ a+d by linarith only [hhd])
      (by linarith) (hh.trans_le hhd) he (by linarith) Q₁ Q₂ hObs hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
    rwa [show a+d-(a+h) = d-h by ring] at h0
  have hArea := ShellScale.shell_area_bound ha hb hM he (by linarith : 0 ≤ p) hh
    (hhd.trans hdL) hhd hd hErr hU
  have hBound : IntegrableOn (fun x => F (a+x) * (C*h^(-3/2:ℝ))) (Ioc h d) := by
    have : IsFiniteMeasure (volume.restrict (Ioc h d)) := ⟨by simp [Real.volume_Ioc]⟩
    have hFm : Measurable (fun x : ℝ => F (a+x)) :=
      (continuous_abs.measurable.comp ((tail_measurable Q₁).sub (tail_measurable Q₂))).comp (by fun_prop)
    have hFi : IntegrableOn (fun x : ℝ => F (a+x)) (Ioc h d) := by
      refine Integrable.of_bound hFm.aestronglyMeasurable (Q₁.real univ + Q₂.real univ)
        (ae_of_all _ (fun x => ?_))
      change ‖|tail Q₁ (a+x) - tail Q₂ (a+x)|‖ ≤ Q₁.real univ + Q₂.real univ
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      refine (abs_sub_le _ 0 _).trans ?_
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (tail_nonneg Q₁ _),
        abs_of_nonneg (tail_nonneg Q₂ _)]
      exact add_le_add (tail_le Q₁ _) (tail_le Q₂ _)
    exact hFi.mul_const _
  calc
    _ ≤ ∫ x in Ioc h d, F (a+x) * (C*h^(-3/2:ℝ)) := by
      apply setIntegral_mono_on (hf.mono_set (Ioc_subset_Ioc hh.le hdL)) hBound measurableSet_Ioc
      intro x hx
      have hdx : |deriv (properTime a β) (a+x)| ≤ C * x^(-3/2:ℝ) :=
        ProperTimeDerivative.norm_deriv_properTime_le ha hβ (hh.trans hx.1) (by linarith [hx.2])
      apply mul_le_mul_of_nonneg_left (hdx.trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hh hx.1.le (by norm_num)) hC
    _ = (∫ t in Icc (a+h) (a+d), F t) * (C*h^(-3/2:ℝ)) := by
      rw [integral_mul_const, hShift]
    _ ≤ (G * Real.sqrt ε * h^((p+1)/2)) * (C*h^(-3/2:ℝ)) :=
      mul_le_mul_of_nonneg_right hArea (mul_nonneg hC (Real.rpow_nonneg hh.le _))
    _ = _ := by
      change _ = C * G * Real.sqrt ε * h^(p/2-1)
      rw [show (p/2-1) = (p+1)/2 + (-3/2) by ring, Real.rpow_add hh]
      ring

/-- A negative sector-time moment controls recovery through the singular proper-time map. -/
theorem proper_time_tail_distance_le {a b β M p : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hp : 1/2 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∀ (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂],
      (∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε) →
      (∀ᵐ w ∂Q₁, a < w.1) → (∀ᵐ w ∂Q₂, a < w.1) →
      Integrable (fun w => (w.1-a)^(-p)) Q₁ → Integrable (fun w => (w.1-a)^(-p)) Q₂ →
      (∫ w, (w.1-a)^(-p) ∂Q₁) ≤ M → (∫ w, (w.1-a)^(-p) ∂Q₂) ≤ M →
      (∫ x in Ioc 0 (b-a), properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
        C * ε ^ ((p - 1/2) / (p + 1)) := by
  let L := b-a
  let C₀ := β*b*((2*a)^(-3/2:ℝ))
  let G := Real.sqrt L + b * Real.sqrt (2/a + 6 * (a⁻¹ * ((2:ℝ)^p * M)))
  let q := (2:ℝ)^(p/2-1)
  let C₁ := 2*M*C₀/(p-1/2)
  let C₂ := C₀*G/(1-q)
  have hL : 0 < L := sub_pos.mpr hab
  have hb : 0 ≤ b := (ha.trans hab).le
  have hp₀ : 0 ≤ p := by linarith
  have hExp : p/2-1 < 0 := by linarith
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hExp
  have hqden : 0 < 1-q := sub_pos.mpr hq₁
  have hpn : 0 < p-1/2 := sub_pos.mpr hp
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro ε he he₁ Q₁ Q₂ _ _ hObs hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
  let δ := CutoffScale.cutoff ε p
  have hδ : 0 < δ := Real.rpow_pos_of_pos he _
  have hRate : 0 ≤ CutoffScale.rate ε p := Real.rpow_nonneg he.le _
  let f := properTimeTailDistanceDensity β Q₁ Q₂
  have near (d : ℝ) (hd : 0 ≤ d) (hdL : d ≤ L) :
      IntegrableOn f (Ioc 0 d) ∧ (∫ x in Ioc 0 d, f x) ≤ C₁*d^(p-1/2) := by
    have h := near_proper_time_bound ha hβ hd hdL hp Q₁ Q₂ hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
    refine ⟨h.1, h.2.trans_eq ?_⟩
    dsimp [C₁, C₀]
    ring
  have hin := (near L hL.le le_rfl).1
  by_cases hδL : δ ≤ L
  · have hNear := (near δ hδ.le hδL).2
    rw [show δ^(p-1/2) = CutoffScale.rate ε p from CutoffScale.near_power he.le] at hNear
    have hFar :
        (∫ x in Ioc δ L, f x) ≤ C₂ * CutoffScale.rate ε p := by
      let A := C₀*G*Real.sqrt ε * δ^(p/2-1)
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hFar0 := DyadicIntegral.integral_le_geometric
        (δ := δ) (L := L) (A := A) (B := 0) (C := 0) (q := q) (r := 0) (s := 0)
        hδ hq hq₁ le_rfl zero_lt_one le_rfl zero_lt_one
        (hin.mono_set (Ioc_subset_Ioc hδ.le le_rfl))
      have hShell (n : ℕ) :
          (∫ x in DyadicIntegral.shell δ L n, f x) ≤ A*q^n+0*(0:ℝ)^n+0*(0:ℝ)^n := by
        let h := (2:ℝ)^n*δ
        let d := min ((2:ℝ)^(n+1)*δ) L
        have hh : 0 < h := by dsimp [h]; positivity
        have hd : d ≤ 2*h := by
          apply (min_le_left ..).trans
          dsimp [h]
          rw [pow_succ]
          ring_nf
          exact le_rfl
        have hδh : δ ≤ h := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) hδ.le
        have hdL : d ≤ L := min_le_right ..
        simp only [zero_mul, add_zero]
        by_cases hhd : h ≤ d
        · have hB := proper_time_shell_bound ha hβ hh hhd hd hdL he.le hp hM
            (CutoffScale.error_le_shell_power he he₁ hp₀ hδh)
            Q₁ Q₂ hObs hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂ hin
          change (∫ x in Ioc h d, f x) ≤ A*q^n
          apply hB.trans_eq
          change C₀*G*Real.sqrt ε * ((2:ℝ)^n*δ)^(p/2-1) = _
          rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^n) hδ.le,
            ← Real.rpow_natCast (x := (2:ℝ)), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
            mul_comm (n:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
          dsimp [A, q]
          ring
        · have hEmpty : Ioc h d = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hhd))
          change (∫ x in Ioc h d, f x) ≤ A*q^n
          simpa [hEmpty] using mul_nonneg hA (pow_nonneg hq n)
      have hResult := hFar0 hShell
      simp only [zero_div, add_zero] at hResult
      refine hResult.trans_eq ?_
      dsimp [A, C₂]
      rw [mul_assoc (C₀*G), show Real.sqrt ε * δ^(p/2-1) = CutoffScale.rate ε p from
        CutoffScale.outer_power he hp₀]
      ring
    have hsplit : Ioc 0 δ ∪ Ioc δ L = Ioc 0 L := Ioc_union_Ioc_eq_Ioc hδ.le hδL
    have hdis : Disjoint (Ioc 0 δ) (Ioc δ L) := Ioc_disjoint_Ioc_of_le le_rfl
    change (∫ x in Ioc 0 L, f x) ≤ _
    rw [← hsplit, setIntegral_union hdis measurableSet_Ioc (near δ hδ.le hδL).1
      (hin.mono_set (Ioc_subset_Ioc hδ.le le_rfl)), add_mul]
    exact add_le_add hNear hFar
  · have hx := Real.rpow_le_rpow hL.le (le_of_not_ge hδL) hpn.le
    have hNear := (near L hL.le le_rfl).2.trans (mul_le_mul_of_nonneg_left hx hC₁)
    rw [show δ^(p-1/2) = CutoffScale.rate ε p from CutoffScale.near_power he.le] at hNear
    exact hNear.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hRate)

end D5.S3.Analytic.Interpolation.FirstTransitionStability
