/- GID: D5/S3/Analytic/Interpolation/FirstTransitionStability
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/FirstTransitionStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform error in a first-transition survival curve controls the area between the sector-time tails. -/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter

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

end D5.S3.Analytic.Interpolation.FirstTransitionStability
