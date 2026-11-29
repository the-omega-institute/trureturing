/- GID: D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation
   generality: I
   mirror-B: D5/B/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.claim; result=D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.result; claim=D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.claim
   digest: Sixteen consecutive ordinal scores increase the Pearson correlation of a Frank law. -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral

open MeasureTheory Set ProbabilityTheory
open D5.S3.Analytic.Probability.FrankCopula
open scoped ENNReal BigOperators

namespace D5.S3.Analytic.Probability.FrankCopula.BarbieroNonInflationRefutation

noncomputable section

private def unit : Set ℝ := Icc 0 1

private def uniform : Measure ℝ := volume.restrict unit

private def w (x : ℝ) : ℝ := 1 - Real.exp (-x)

private def denominator (T u v : ℝ) : ℝ := w T - w (T*u) * w (T*v)

private def cdf (T u v : ℝ) : ℝ :=
  if T = 0 then u * v else -Real.log (denominator T u v / w T) / T

private def derivativeX (T u v : ℝ) : ℝ :=
  Real.exp (-(T*u)) * w (T*v) / denominator T u v

private def density (T u v : ℝ) : ℝ :=
  T * w T * Real.exp (-(T*u)) * Real.exp (-(T*v)) / denominator T u v ^ 2

private theorem w_pos {T : ℝ} (hT : 0 < T) : 0 < w T := by
  unfold w
  linarith [Real.exp_lt_exp.mpr (neg_lt_zero.mpr hT), Real.exp_zero]

private theorem w_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ w x := by
  unfold w
  linarith [Real.exp_le_exp.mpr (neg_nonpos.mpr hx), Real.exp_zero]

private theorem denominator_pos {T u v : ℝ} (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    0 < denominator T u v := by
  have hle : w (T*u) ≤ w T := by
    unfold w
    have h := Real.exp_le_exp.mpr (show -T ≤ -(T*u) by nlinarith [hu.2])
    linarith
  have hv' := w_nonneg (mul_nonneg hT.le hv.1)
  have hw := w_pos hT
  have e := Real.exp_pos (-(T*v))
  have h := mul_le_mul_of_nonneg_right hle hv'
  unfold denominator
  calc
    0 < w T * Real.exp (-(T*v)) := mul_pos hw e
    _ ≤ w T - w (T*u) * w (T*v) := by unfold w at *; nlinarith

private theorem density_pos {T u v : ℝ} (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    0 < density T u v := by
  have hD := denominator_pos hT hu hv
  have hw := w_pos hT
  unfold density
  positivity

private theorem deriv_w (T t : ℝ) :
    HasDerivAt (fun z => w (T*z)) (T * Real.exp (-(T*t))) t := by
  have h := ((hasDerivAt_id t).const_mul T).neg.exp
  convert (hasDerivAt_const t (1 : ℝ)).sub h using 1
  · rfl
  · simp [id]
    ring

private theorem deriv_partial {T u v : ℝ} (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    HasDerivAt (derivativeX T u) (density T u v) v := by
  have hd := denominator_pos hT hu hv
  have h' := (((deriv_w T v).const_mul (w (T*u))).const_sub (w T))
  unfold derivativeX density
  convert (((deriv_w T v).const_mul (Real.exp (-(T*u)))).div h' hd.ne') using 1
  · rfl
  · unfold denominator
    ring

private theorem deriv_cdf {T u v : ℝ} (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    HasDerivAt (fun x => cdf T x v) (derivativeX T u v) u := by
  have hd := denominator_pos hT hu hv
  have hw := w_pos hT
  have h' := (((deriv_w T u).mul_const (w (T*v))).const_sub (w T)).div_const (w T)
  have h'' := (h'.log (div_ne_zero hd.ne' hw.ne')).neg.div_const T
  simp only [cdf, ite_eq_right hT.ne']
  convert h'' using 1
  · rfl
  · unfold derivativeX
    change _ = -((-(T * Real.exp (-(T * u)) * w (T * v)) / w T) /
      (denominator T u v / w T)) / T
    field_simp [hT.ne', hw.ne', hd.ne']

private theorem partial_zero (T u : ℝ) : derivativeX T u 0 = 0 := by
  simp [derivativeX, w]

private theorem cdf_zero (T v : ℝ) : cdf T 0 v = 0 := by
  by_cases h : T = 0
  · simp [cdf, h]
  · by_cases hp : w T = 0 <;> simp [cdf, h, denominator, show w 0 = 0 by simp [w], hp]

private theorem cdf_one {T u : ℝ} (hT : 0 < T) :
    cdf T u 1 = u := by
  have hw := w_pos hT
  have h : denominator T u 1 / w T = Real.exp (-(T*u)) := by
    unfold denominator
    rw [mul_one]
    field_simp
    unfold w
    ring
  rw [cdf, ite_eq_right hT.ne', h, Real.log_exp, neg_neg]
  field_simp

private theorem cdf_comm (T u v : ℝ) : cdf T u v = cdf T v u := by
  simp only [cdf, denominator, mul_comm (w (T*u)) (w (T*v))]
  split <;> ring

private theorem integrable_density_rectangle {T u v : ℝ}
    (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    IntegrableOn (fun p : ℝ × ℝ => density T p.1 p.2) (Icc 0 u ×ˢ Icc 0 v) := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  intro p hp
  have hpu : p.1 ∈ unit := ⟨hp.1.1, hp.1.2.trans hu.2⟩
  have hpv : p.2 ∈ unit := ⟨hp.2.1, hp.2.2.trans hv.2⟩
  have hD := (denominator_pos hT hpu hpv).ne'
  exact ((by unfold w; fun_prop :
    Continuous (fun x : ℝ × ℝ => T * w T * Real.exp (-(T*x.1)) * Real.exp (-(T*x.2)))).continuousAt.div
    (by unfold denominator w; fun_prop) (pow_ne_zero _ hD)).continuousWithinAt

private theorem density_rectangle_integral {T u v : ℝ}
    (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    ∫ p in Icc 0 u ×ˢ Icc 0 v, density T p.1 p.2 = cdf T u v := by
  have hint := integrable_density_rectangle hT hu hv
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  have hinner : ∀ x ∈ Icc (0 : ℝ) u, ∫ y in Icc (0 : ℝ) v, density T x y = derivativeX T x v := by
    intro x hx
    have hxu : x ∈ unit := ⟨hx.1, hx.2.trans hu.2⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := derivativeX T x)
      (fun y hy => by
        rw [uIcc_of_le hv.1] at hy
        exact deriv_partial hT hxu ⟨hy.1, hy.2.trans hv.2⟩)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hv.1]
        intro y hy
        have hDy := (denominator_pos hT hxu ⟨hy.1, hy.2.trans hv.2⟩).ne'
        change ContinuousWithinAt (fun z => density T x z) (Icc 0 v) y
        unfold density
        have hdcont : Continuous (fun z => (denominator T x z)^2) := by
          unfold denominator w
          fun_prop
        exact ((by unfold w; fun_prop : Continuous (fun z => T * w T * Real.exp (-(T*x)) * Real.exp (-(T*z)))).continuousAt.div
          hdcont.continuousAt (pow_ne_zero 2 hDy)).continuousWithinAt)]
    rw [partial_zero, sub_zero]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => cdf T x v)
    (fun x hx => by
      rw [uIcc_of_le hu.1] at hx
      exact deriv_cdf hT ⟨hx.1, hx.2.trans hu.2⟩ hv)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu.1]
      intro x hx
      have hDx := (denominator_pos hT ⟨hx.1, hx.2.trans hu.2⟩ hv).ne'
      unfold derivativeX
      have hdcont : Continuous (fun z => denominator T z v) := by unfold denominator w; fun_prop
      exact ((by unfold w; fun_prop : Continuous (fun z => Real.exp (-(T*z)) * w (T*v))).continuousAt.div
        hdcont.continuousAt hDx).continuousWithinAt)]
  rw [cdf_zero, sub_zero]

private def law (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (unit ×ˢ unit)).withDensity fun p => ENNReal.ofReal (density T p.1 p.2)

private theorem law_rectangle {T u v : ℝ}
    (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    law T (Icc 0 u ×ˢ Icc 0 v) = ENNReal.ofReal (cdf T u v) := by
  rw [law, withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc)]
  have hsub : Icc 0 u ×ˢ Icc 0 v ⊆ unit ×ˢ unit := fun _ hp =>
    ⟨⟨hp.1.1, hp.1.2.trans hu.2⟩, ⟨hp.2.1, hp.2.2.trans hv.2⟩⟩
  rw [inter_eq_left.mpr hsub, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_density_rectangle hT hu hv), density_rectangle_integral hT hu hv]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact (density_pos hT (hsub hp).1 (hsub hp).2).le

private theorem law_restrict (T : ℝ) : (law T).restrict (unit ×ˢ unit) = law T := by
  have hs : MeasurableSet (unit ×ˢ unit) := measurableSet_Icc.prod measurableSet_Icc
  rw [law, restrict_withDensity hs, Measure.restrict_restrict hs, inter_self]

private theorem law_ae (T : ℝ) : ∀ᵐ p ∂law T, p ∈ unit ×ˢ unit := by
  rw [← law_restrict T]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem law_probability {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (law T) := by
  constructor
  calc
    law T univ = (law T).restrict (unit ×ˢ unit) univ := by rw [law_restrict]
    _ = law T (Icc 0 1 ×ˢ Icc 0 1) := by rw [Measure.restrict_apply_univ]; rfl
    _ = 1 := by rw [law_rectangle hT (by simp [unit]) (by simp [unit]), cdf_one hT]; simp


private theorem law_lower {T u v : ℝ} (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    law T (Iic u ×ˢ Iic v) = ENNReal.ofReal (cdf T u v) := by
  conv_lhs => rw [← law_restrict T]
  rw [Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic)]
  have h : (Iic u ×ˢ Iic v) ∩ (unit ×ˢ unit) = Icc 0 u ×ˢ Icc 0 v := by
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Iic, unit, mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨⟨h3,_⟩,⟨h4,_⟩⟩⟩
      exact ⟨⟨h3,h1⟩,⟨h4,h2⟩⟩
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact ⟨⟨h2,h4⟩,⟨⟨h1,h2.trans hu.2⟩,⟨h3,h4.trans hv.2⟩⟩⟩
  rw [h, law_rectangle hT hu hv]

private theorem uniform_lower {x : ℝ} (hx : x ∈ unit) :
    uniform (Iic x) = ENNReal.ofReal x := by
  have heq : Iic x ∩ unit = Icc 0 x := by
    ext z
    simp only [unit, mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1,h2,_⟩ => ⟨h2,h1⟩, fun ⟨h1,h2⟩ => ⟨h2,h1,h2.trans hx.2⟩⟩
  rw [uniform, Measure.restrict_apply measurableSet_Iic, heq, Real.volume_Icc, sub_zero]

private theorem eq_uniform {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hs : ν.restrict unit = ν)
    (h : ∀ x ∈ unit, ν (Iic x) = ENNReal.ofReal x) :
    ν = uniform := by
  apply Measure.ext_of_Iic
  intro x
  by_cases hx0 : x < 0
  · have hn : Iic x ∩ unit = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (not_le_of_gt hx0) (hy.2.1.trans hy.1)
    conv_lhs => rw [← hs]
    rw [uniform, Measure.restrict_apply measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic, hn]
    simp
  · by_cases hx1 : 1 ≤ x
    · have hn : Iic x ∩ unit = unit := inter_eq_right.mpr (fun _ hy => hy.2.trans hx1)
      have hν : ν (Iic x) = ν (Iic 1) := by
        calc
          ν (Iic x) = (ν.restrict unit) (Iic x) := by rw [hs]
          _ = ν unit := by rw [Measure.restrict_apply measurableSet_Iic, hn]
          _ = (ν.restrict unit) (Iic 1) := by
            rw [Measure.restrict_apply measurableSet_Iic, inter_eq_right.mpr (fun _ hy => hy.2)]
          _ = ν (Iic 1) := by rw [hs]
      rw [hν, h _ (by simp [unit]), uniform, Measure.restrict_apply measurableSet_Iic, hn]
      simp [unit, Real.volume_Icc]
    · exact (h x ⟨le_of_not_gt hx0, le_of_not_ge hx1⟩).trans
        (uniform_lower ⟨le_of_not_gt hx0, le_of_not_ge hx1⟩).symm

private theorem law_marginal {T : ℝ} (hT : 0 < T) (first : Bool) :
    (law T).map (fun p => if first then p.1 else p.2) = uniform := by
  let := law_probability hT
  let g : ℝ × ℝ → ℝ := fun p => if first then p.1 else p.2
  have hg : Measurable g := by cases first <;> simp [g, measurable_fst, measurable_snd]
  change (law T).map g = uniform
  apply eq_uniform
  · apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hg.aemeasurable (measurableSet_Icc : MeasurableSet unit)).2
    filter_upwards [law_ae T] with p hp
    cases first
    · exact hp.2
    · exact hp.1
  · intro x hx
    rw [Measure.map_apply hg measurableSet_Iic]
    conv_lhs => rw [← law_restrict T]
    rw [Measure.restrict_apply (hg measurableSet_Iic)]
    cases first
    · have hset : g ⁻¹' Iic x ∩ (unit ×ˢ unit) = Icc 0 1 ×ˢ Icc 0 x := by
        ext p
        simp only [g, Bool.false_eq_true, mem_inter_iff, mem_preimage,
          mem_Iic, unit, mem_prod, mem_Icc]
        constructor
        · rintro ⟨h1,h2,⟨h3,_⟩⟩
          exact ⟨h2,h3,h1⟩
        · rintro ⟨h1,h2,h3⟩
          exact ⟨h3,h1,h2,h3.trans hx.2⟩
      rw [hset, law_rectangle hT (by simp [unit]) hx, cdf_comm, cdf_one hT]
    · have hset : g ⁻¹' Iic x ∩ (unit ×ˢ unit) = Icc 0 x ×ˢ Icc 0 1 := by
        ext p
        simp only [g, ite_true, mem_inter_iff, mem_preimage, mem_Iic, unit, mem_prod, mem_Icc]
        constructor
        · rintro ⟨h1,⟨h2,_⟩,h3⟩
          exact ⟨⟨h2,h1⟩,h3⟩
        · rintro ⟨⟨h1,h2⟩,h3⟩
          exact ⟨h2,⟨h1,h2.trans hx.2⟩,h3⟩
      rw [hset, law_rectangle hT hx (by simp [unit]), cdf_one hT]


private def pearson {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  covariance f g μ / (Real.sqrt (variance f μ) * Real.sqrt (variance g μ))

private def below {Ω : Type*} (s : Set Ω) : Ω → ℝ := s.indicator 1

private theorem indicator_lp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) : MemLp (below s) 2 μ := by
  apply MemLp.of_bound (f := below s) (measurable_const.indicator hs).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [below, hx]

private theorem below_mul {Ω : Type*} (s t : Set Ω) :
    (fun ω => below s ω * below t ω) = below (s ∩ t) := by
  ext ω
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [below, hs, ht]

private theorem covariance_below {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    covariance (below s) (below t) μ = μ.real (s ∩ t) - μ.real s * μ.real t := by
  rw [covariance_eq_sub (indicator_lp μ hs) (indicator_lp μ ht)]
  simp only [Pi.mul_apply, below_mul]
  simp only [below, integral_indicator_one (hs.inter ht), integral_indicator_one hs,
    integral_indicator_one ht]

private def coordinate (first : Bool) (p : ℝ × ℝ) : ℝ := if first then p.1 else p.2

private theorem coordinate_measurable (first : Bool) : Measurable (coordinate first) := by
  cases first
  · exact measurable_snd
  · exact measurable_fst

private def lowerEvent (first : Bool) (x : ℝ) : Set (ℝ × ℝ) := coordinate first ⁻¹' Iic x

private theorem lowerEvent_measurable (first : Bool) (x : ℝ) :
    MeasurableSet (lowerEvent first x) := coordinate_measurable first measurableSet_Iic

private theorem cdf_nonneg {T u v : ℝ} (hT : 0 < T) (hu : u ∈ unit) (hv : v ∈ unit) :
    0 ≤ cdf T u v := by
  rw [← density_rectangle_integral hT hu hv]
  apply setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  exact (density_pos hT ⟨hp.1.1, hp.1.2.trans hu.2⟩
    ⟨hp.2.1, hp.2.2.trans hv.2⟩).le

private theorem lowerEvent_prob {T x : ℝ} (hT : 0 < T) (hx : x ∈ unit) (first : Bool) :
    (law T).real (lowerEvent first x) = x := by
  rw [measureReal_def, lowerEvent, ← Measure.map_apply (coordinate_measurable first) measurableSet_Iic]
  change ((law T).map (fun p => if first then p.1 else p.2) (Iic x)).toReal = x
  rw [law_marginal hT first, uniform_lower hx, ENNReal.toReal_ofReal hx.1]

private theorem joint_below_cov {T x y : ℝ} (hT : 0 < T) (hx : x ∈ unit) (hy : y ∈ unit) :
    covariance (below (lowerEvent true x)) (below (lowerEvent false y)) (law T) =
      cdf T x y - x*y := by
  let := law_probability hT
  rw [covariance_below (lowerEvent_measurable _ _) (lowerEvent_measurable _ _),
    lowerEvent_prob hT hx, lowerEvent_prob hT hy]
  change (law T).real (Iic x ×ˢ Iic y) - x*y = _
  rw [measureReal_def, law_lower hT hx hy, ENNReal.toReal_ofReal (cdf_nonneg hT hx hy)]

private theorem same_below_cov {T x y : ℝ} (hT : 0 < T) (hx : x ∈ unit) (hy : y ∈ unit)
    (first : Bool) :
    covariance (below (lowerEvent first x)) (below (lowerEvent first y)) (law T) =
      min x y - x*y := by
  let := law_probability hT
  rw [covariance_below (lowerEvent_measurable _ _) (lowerEvent_measurable _ _),
    lowerEvent_prob hT hx, lowerEvent_prob hT hy]
  have hh : lowerEvent first x ∩ lowerEvent first y = lowerEvent first (min x y) := by
    ext p
    simp [lowerEvent]
  rw [hh, lowerEvent_prob hT ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩]

private def score (s : Finset ℕ) (threshold : ℕ → ℝ) (first : Bool) (p : ℝ × ℝ) : ℝ :=
  (1 + s.card : ℝ) - (∑ j ∈ s, below (lowerEvent first (threshold j))) p

private theorem score_memLp (T : ℝ) [IsProbabilityMeasure (law T)] (s : Finset ℕ)
    (threshold : ℕ → ℝ) (first : Bool) :
    MemLp (score s threshold first) 2 (law T) :=
  (memLp_const (1 + s.card : ℝ)).sub (memLp_finsetSum' _ fun j _ =>
    indicator_lp _ (lowerEvent_measurable first (threshold j)))

private theorem score_covariance {T : ℝ} (hT : 0 < T) (s t : Finset ℕ)
    (a b : ℕ → ℝ) (i j : Bool) :
    covariance (score s a i) (score t b j) (law T) = ∑ x ∈ s, ∑ y ∈ t,
      covariance (below (lowerEvent i (a x))) (below (lowerEvent j (b y))) (law T) := by
  let := law_probability hT
  have hs := memLp_finsetSum' s (fun k _ =>
    indicator_lp (law T) (lowerEvent_measurable i (a k)))
  have ht := memLp_finsetSum' t (fun k _ =>
    indicator_lp (law T) (lowerEvent_measurable j (b k)))
  change covariance (fun p => (1 + s.card : ℝ) -
      (∑ x ∈ s, below (lowerEvent i (a x))) p) (fun p => (1 + t.card : ℝ) -
      (∑ y ∈ t, below (lowerEvent j (b y))) p) (law T) = _
  rw [covariance_const_sub_left (hs.integrable (by norm_num)) _,
    covariance_const_sub_right (ht.integrable (by norm_num)) _, neg_neg,
    covariance_sum_sum']
  · exact fun x _ => indicator_lp _ (lowerEvent_measurable _ _)
  · exact fun x _ => indicator_lp _ (lowerEvent_measurable _ _)

private def isFrank (T : ℝ) (μ : Measure (ℝ × ℝ)) : Prop :=
  μ.map Prod.fst = uniform ∧ μ.map Prod.snd = uniform ∧
    ∀ u ∈ unit, ∀ v ∈ unit, μ (Iic u ×ˢ Iic v) = ENNReal.ofReal (cdf T u v)

private theorem law_isFrank {T : ℝ} (hT : 0 < T) : isFrank T (law T) :=
  ⟨law_marginal hT true, law_marginal hT false, fun _ hu _ hv => law_lower hT hu hv⟩

/-- Population Pearson correlation cannot increase in magnitude when both coordinates of a
bivariate Frank copula are scored by consecutive, equally spaced integer categories. -/
def claim : Prop :=
  ∀ (T : ℝ) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ], isFrank T μ →
    ∀ (s t : Finset ℕ) (a b : ℕ → ℝ), s.Nonempty → t.Nonempty →
      StrictMonoOn a (↑s : Set ℕ) → StrictMonoOn b (↑t : Set ℕ) →
      (∀ j ∈ s, a j ∈ Ioo (0 : ℝ) 1) → (∀ j ∈ t, b j ∈ Ioo (0 : ℝ) 1) →
      |pearson μ (score s a true) (score t b false)| ≤
        |pearson μ Prod.fst Prod.snd|


private def grid : List ℕ := [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18]

private def logSeries (z : ℚ) : ℚ :=
  2 * ((List.range 12).map fun k => z ^ (2*k+1) / (2*k+1 : ℕ)).sum

private def atanhArg (y : ℚ) : ℚ := (y-1)/(y+1)

private def logLower (y : ℚ) : ℚ := logSeries (atanhArg y)

private def logUpper (y : ℚ) : ℚ :=
  logLower y + 2 * atanhArg y ^ 25 / (1 - atanhArg y ^ 2)

private theorem logBounds (y : ℚ) (hy : 1 ≤ y) :
    (logLower y : ℝ) ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ (logUpper y : ℝ) := by
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy
  let z : ℝ := ((y : ℝ) - 1) / ((y : ℝ) + 1)
  have hpos : 0 < (y : ℝ) + 1 := by linarith
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) hpos.le
  have hz₁ : z < 1 := (div_lt_one hpos).2 (by linarith)
  have hz : (1+z)/(1-z) = (y : ℝ) := by
    dsimp [z]
    field_simp
    ring
  have hs : (logLower y : ℝ) =
      2 * ∑ k ∈ Finset.range 12, z ^ (2*k+1) / (2*(k : ℝ)+1) := by
    rw [logLower, logSeries, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_list_sum]
    congr 1
    norm_num [Finset.sum_range_succ, List.range, List.range.loop, List.sum_cons, atanhArg, z]
    ac_rfl
  have hu : (logUpper y : ℝ) = (logLower y : ℝ) + 2 * z ^ 25 / (1-z^2) := by
    simp [logUpper, atanhArg, z]
  constructor
  · rw [hs]
    have h := Real.sum_range_le_log_div hz₀ hz₁ 12
    rw [hz] at h
    linarith
  · rw [hu, hs]
    have h := Real.log_div_le_sum_range_add hz₀ hz₁ 12
    rw [hz] at h
    change 1 / 2 * Real.log (y : ℝ) ≤
      (∑ k ∈ Finset.range 12, z ^ (2*k+1) / (2*(k : ℝ)+1)) + z ^ 25 / (1-z^2) at h
    rw [mul_div_assoc]
    linarith

private def r (j k : ℕ) : ℚ :=
  (1/(2^j : ℚ) + 1/(2^k : ℚ) - 1/(2^(j+k) : ℚ) - 1/(2^20 : ℚ)) / (1-1/(2^20 : ℚ))

private def e (j k : ℕ) : ℕ := min j k - 1

private def y (j k : ℕ) : ℚ := 1 / (2 ^ e j k * r j k)

private def scale : ℕ := 1000000

private def roundedCDF (j k : ℕ) : ℤ :=
  ⌊(scale : ℚ) * (e j k * logLower 2 + logLower (y j k)) / (20 * logUpper 2)⌋

private theorem y_ge : ∀ j ∈ grid, ∀ k ∈ grid, 1 ≤ y j k := by
  have h : (grid.all fun j => grid.all fun k => decide (1 ≤ y j k)) = true := by
    decide +kernel
  intro j hj k hk
  exact of_decide_eq_true ((List.all_eq_true.mp (List.all_eq_true.mp h j hj)) k hk)

private theorem r_pos : ∀ j ∈ grid, ∀ k ∈ grid, 0 < r j k := by
  have h : (grid.all fun j => grid.all fun k => decide (0 < r j k)) = true := by
    decide +kernel
  intro j hj k hk
  exact of_decide_eq_true ((List.all_eq_true.mp (List.all_eq_true.mp h j hj)) k hk)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem ordinal_rational :
    (9194/10000 : ℚ) * (537/20 : ℚ) + 225/4 <
      ((grid.map fun j => (grid.map fun k => roundedCDF j k).sum).sum : ℤ) / (scale : ℚ) := by
  decide +kernel

private def a : ℚ :=
  ((List.range 32).map fun k => 1 / ((k+1 : ℕ) : ℚ)^2).sum + 1/33

private def b : ℚ :=
  ((List.range 32).map fun k => 1 / ((k+1 : ℕ) : ℚ)^3).sum + 1/(2*32^2)

private theorem latent_rational :
    1 - 12 * a / (20 * logUpper 2)^2 +
      48 * b / (20 * logLower 2)^3 < (919/1000 : ℚ) := by
  decide +kernel

private theorem parameter_rational : (13 : ℚ) < 20 * logLower 2 ∧ 20 * logUpper 2 < 14 := by
  decide +kernel

private def witnessT : ℝ := 20 * Real.log 2

private def threshold (j : ℕ) : ℝ := (j : ℝ)/20

private def indices : Finset ℕ := grid.toFinset

private theorem grid_nodup : grid.Nodup := by decide

private theorem grid_bounds {j : ℕ} (hj : j ∈ indices) : threshold j ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ j ∈ indices, 0 < j ∧ j < 20 := by decide
  have h' := h j hj
  have h0 : 0 < (j : ℝ) := by exact_mod_cast h'.1
  have h1 : (j : ℝ) < 20 := by exact_mod_cast h'.2
  constructor <;> unfold threshold <;> linarith

private theorem parameter_bounds : ((20 * logLower 2 : ℚ) : ℝ) ≤ witnessT ∧
    witnessT ≤ ((20 * logUpper 2 : ℚ) : ℝ) := by
  obtain ⟨hl, hu⟩ := logBounds 2 (by norm_num)
  constructor
  · push_cast
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  · push_cast
    exact mul_le_mul_of_nonneg_left hu (by norm_num)

private theorem witnessT_pos : 0 < witnessT := by
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

private theorem exp_grid (j : ℕ) :
    Real.exp (-(witnessT * threshold j)) = 1 / (2 : ℝ)^j := by
  have h : -(witnessT * threshold j) = -((j : ℝ) * Real.log 2) := by
    unfold witnessT threshold
    ring
  rw [h, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

private theorem arg_grid (j k : ℕ) :
    denominator witnessT (threshold j) (threshold k) / w witnessT = (r j k : ℝ) := by
  have h : Real.exp (-witnessT) = 1 / (2 : ℝ)^20 := by
    convert exp_grid 20 using 3
    norm_num [threshold]
  simp only [denominator, w, exp_grid, h, r, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
    Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, pow_add]
  push_cast
  ring

private theorem cdf_bound {j k : ℕ} (hj : j ∈ indices) (hk : k ∈ indices) :
    (roundedCDF j k : ℝ) / scale ≤ cdf witnessT (threshold j) (threshold k) := by
  have hj' : j ∈ grid := List.mem_toFinset.mp hj
  have hk' : k ∈ grid := List.mem_toFinset.mp hk
  have hy := y_ge j hj' k hk'
  have hr := r_pos j hj' k hk'
  have hr' : (0 : ℝ) < (r j k : ℝ) := by exact_mod_cast hr
  have hy' : (0 : ℝ) < (y j k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hy)
  have hfac : ((2 : ℝ)^e j k) * (y j k : ℝ) = (r j k : ℝ)⁻¹ := by
    push_cast [y]
    field_simp
  have hlog : -Real.log (r j k : ℝ) = (e j k : ℝ) * Real.log 2 + Real.log (y j k : ℝ) := by
    rw [← Real.log_inv, ← hfac, Real.log_mul (by positivity) hy'.ne', Real.log_pow]
  have h1 := (logBounds 2 (by norm_num)).1
  have h2 := (logBounds _ hy).1
  let v : ℚ := e j k * logLower 2 + logLower (y j k)
  let u : ℚ := 20 * logUpper 2
  have hu : 0 < (u : ℝ) := witnessT_pos.trans_le parameter_bounds.2
  have hv : 0 ≤ (v : ℝ) := by
    have logLo_nonneg (d : ℚ) (hd : 1 ≤ d) : 0 ≤ (logLower d : ℝ) := by
      have hd' : 0 ≤ atanhArg d := div_nonneg (sub_nonneg.mpr hd) (by linarith)
      exact_mod_cast (show 0 ≤ logLower d by
        unfold logLower logSeries
        exact mul_nonneg (by norm_num) (List.sum_nonneg fun x hx => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          positivity))
    push_cast [v]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (logLo_nonneg 2 (by norm_num)))
      (logLo_nonneg _ hy)
  have hnum : (v : ℝ) ≤ -Real.log (r j k : ℝ) := by
    rw [hlog]
    push_cast [v]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
  have hf := Int.floor_le ((scale : ℚ) * v / u)
  have hf' : ((roundedCDF j k : ℤ) : ℝ) ≤ (scale : ℝ) * (v : ℝ) / (u : ℝ) := by
    exact_mod_cast hf
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  calc
    _ ≤ (v : ℝ) / (u : ℝ) := by
      apply (div_le_iff₀ hs).2
      linear_combination hf'
    _ ≤ (v : ℝ) / witnessT := div_le_div_of_nonneg_left hv witnessT_pos parameter_bounds.2
    _ ≤ -Real.log (r j k : ℝ) / witnessT := div_le_div_of_nonneg_right hnum witnessT_pos.le
    _ = _ := by rw [cdf, ite_eq_right witnessT_pos.ne', arg_grid]

private theorem sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    (∑ x ∈ l.toFinset, f x) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hl
    simp [Finset.sum_insert, h.1, ih h.2]

private theorem witness_cdf_sum :
    (9194/10000 : ℝ) * (537/20) + 225/4 <
      ∑ j ∈ indices, ∑ k ∈ indices, cdf witnessT (threshold j) (threshold k) := by
  have hr := ordinal_rational
  have hr' : (9194/10000 : ℝ) * (537/20) + 225/4 <
      (((grid.map fun j => (grid.map fun k => roundedCDF j k).sum).sum : ℤ) : ℝ) / scale := by
    let m : ℤ := (grid.map fun j => (grid.map fun k => roundedCDF j k).sum).sum
    change (9194/10000 : ℚ) * (537/20) + 225/4 < (m : ℚ) / (scale : ℚ) at hr
    change (9194/10000 : ℝ) * (537/20) + 225/4 < (m : ℝ) / (scale : ℝ)
    have hh : (((9194/10000 : ℚ) * (537/20 : ℚ) + 225/4 : ℚ) : ℝ) <
        ((((m : ℚ) / (scale : ℚ) : ℚ) : ℝ)) := (Rat.cast_lt (K := ℝ)).2 hr
    push_cast at hh
    exact hh
  refine hr'.trans_le ?_
  rw [show (grid.map fun j => (grid.map fun k => roundedCDF j k).sum).sum =
      ∑ j ∈ indices, ∑ k ∈ indices, roundedCDF j k by
    unfold indices
    simp only [sum_toFinset _ grid_nodup]]
  push_cast
  simp only [Finset.sum_div]
  exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => cdf_bound hj hk

private theorem variance_score_witness (i : Bool) :
    variance (score indices threshold i) (law witnessT) = 537/20 := by
  let := law_probability witnessT_pos
  rw [← covariance_self (score_memLp _ _ _ _).aemeasurable, score_covariance witnessT_pos]
  have h (j) (hj : j ∈ indices) : threshold j ∈ unit :=
    ⟨(grid_bounds hj).1.le, (grid_bounds hj).2.le⟩
  calc
    _ = ∑ j ∈ indices, ∑ k ∈ indices,
        (min (threshold j) (threshold k) - threshold j * threshold k) := by
      exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk =>
        same_below_cov witnessT_pos (h j hj) (h k hk) i
    _ = _ := by
      unfold indices
      simp only [sum_toFinset _ grid_nodup]
      norm_num [grid, threshold, min_def]

private theorem ordinal_witness :
    (9194/10000 : ℝ) <
      pearson (law witnessT) (score indices threshold true) (score indices threshold false) := by
  rw [pearson, variance_score_witness, variance_score_witness,
    Real.mul_self_sqrt (by norm_num), lt_div_iff₀ (by norm_num),
    score_covariance witnessT_pos]
  have h (j) (hj : j ∈ indices) : threshold j ∈ unit :=
    ⟨(grid_bounds hj).1.le, (grid_bounds hj).2.le⟩
  have hc :
      (∑ j ∈ indices, ∑ k ∈ indices, covariance (below (lowerEvent true (threshold j)))
          (below (lowerEvent false (threshold k))) (law witnessT)) =
      ∑ j ∈ indices, ∑ k ∈ indices,
        (cdf witnessT (threshold j) (threshold k) - threshold j * threshold k) := by
    exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk =>
      joint_below_cov witnessT_pos (h j hj) (h k hk)
  rw [hc]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hs : ∑ j ∈ indices, threshold j = 15/2 := by
    unfold indices
    rw [sum_toFinset _ grid_nodup]
    norm_num [grid, threshold]
  rw [hs]
  linarith [witness_cdf_sum]


private theorem coord_lp {T : ℝ} (hT : 0 < T) (i : Bool) : MemLp (coordinate i) 2 (law T) := by
  let := law_probability hT
  refine memLp_of_bounded (a := 0) (b := 1) ?_ (coordinate_measurable i).aestronglyMeasurable 2
  filter_upwards [law_ae T] with p hp
  cases i
  · exact hp.2
  · exact hp.1

private theorem coord_integral {T : ℝ} (hT : 0 < T) (i : Bool) (f : ℝ → ℝ)
    (hf : Measurable f) :
    ∫ p, f (coordinate i p) ∂law T = ∫ u, f u ∂uniform := by
  rw [← integral_map (coordinate_measurable i).aemeasurable hf.aestronglyMeasurable]
  unfold coordinate
  rw [law_marginal hT]

private theorem coord_mean {T : ℝ} (hT : 0 < T) (i : Bool) :
    ∫ p, coordinate i p ∂law T = 1/2 := by
  have h := coord_integral hT i id measurable_id
  change (∫ p, coordinate i p ∂law T) = ∫ u, u ∂uniform at h
  rw [uniform, unit, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id] at h
  simpa using h

private theorem coord_variance {T : ℝ} (hT : 0 < T) (i : Bool) :
    variance (coordinate i) (law T) = 1/12 := by
  let := law_probability hT
  rw [variance_eq_sub (coord_lp hT i), coord_mean hT i]
  have h := coord_integral hT i (fun x => x^2) (by fun_prop)
  rw [uniform, unit, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow] at h
  simp only [Pi.pow_apply]
  rw [h]
  norm_num

private theorem integrate_threshold {u : ℝ} (hu : u ∈ unit) :
    ∫ x, below (Ici u) x ∂uniform = 1-u := by
  have h : Ici u ∩ unit = Icc u 1 := by
    ext z
    simp only [mem_inter_iff, mem_Ici, unit, mem_Icc]
    exact ⟨fun ⟨hz, _, hz'⟩ => ⟨hz,hz'⟩, fun ⟨hz,hz'⟩ => ⟨hz,hu.1.trans hz,hz'⟩⟩
  rw [below, integral_indicator_one measurableSet_Ici, uniform, measureReal_restrict_apply
    measurableSet_Ici, h, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]

private theorem latent_integral {T : ℝ} (hT : 0 < T) :
    (∫ x in unit, ∫ y in unit, cdf T x y) =
      ∫ p, (1-p.1) * (1-p.2) ∂law T := by
  let := law_probability hT
  let ν := uniform.prod uniform
  have : IsFiniteMeasure uniform := by
    constructor
    simp [uniform, unit, Real.volume_Icc]
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (uniform.prod uniform))
  let kernel : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    below {z | z.2.1 ≤ z.1.1 ∧ z.2.2 ≤ z.1.2}
  have hs : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 ≤ z.1.1 ∧ z.2.2 ≤ z.1.2} := by
    exact (measurableSet_le (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1)
      (g := fun z => z.1.1) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2)
        (g := fun z => z.1.2) (by fun_prop) (by fun_prop))
  have hi : Integrable kernel (ν.prod (law T)) :=
    (indicator_lp _ hs).integrable (by norm_num)
  have left (q : ℝ × ℝ) (hq : q ∈ unit ×ˢ unit) :
      ∫ p, kernel (q,p) ∂law T = cdf T q.1 q.2 := by
    have he : (fun p => kernel (q,p)) = below (Iic q.1 ×ˢ Iic q.2) := by
      ext p
      simp [kernel, below, indicator_apply, Prod.le_def]
    rw [he, below, integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic),
      measureReal_def, law_lower hT hq.1 hq.2, ENNReal.toReal_ofReal (cdf_nonneg hT hq.1 hq.2)]
  have right (p : ℝ × ℝ) (hp : p ∈ unit ×ˢ unit) :
      ∫ q, kernel (q,p) ∂ν = (1-p.1) * (1-p.2) := by
    have he : (fun q => kernel (q,p)) = fun q => below (Ici p.1) q.1 * below (Ici p.2) q.2 := by
      ext q
      by_cases h1 : p.1 ≤ q.1 <;> by_cases h2 : p.2 ≤ q.2 <;> simp [kernel, below, h1,h2]
    rw [he, integral_prod_mul, integrate_threshold hp.1, integrate_threshold hp.2]
  have hν : ∀ᵐ q ∂ν, q ∈ unit ×ˢ unit := by
    have h1 : ∀ᵐ x ∂uniform, x ∈ unit := ae_restrict_mem measurableSet_Icc
    exact (Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ unit ×ˢ unit)
      (measurableSet_Icc.prod measurableSet_Icc)).2
      (h1.mono fun x hx => h1.mono fun y hy => ⟨hx,hy⟩)
  calc
    _ = ∫ q, cdf T q.1 q.2 ∂ν := by
      exact (integral_prod _ (Integrable.congr hi.integral_prod_left
        (hν.mono fun q hq => left q hq))).symm
    _ = ∫ q, (∫ p, kernel (q,p) ∂law T) ∂ν :=
      integral_congr_ae (hν.mono fun q hq => (left q hq).symm)
    _ = ∫ p, (∫ q, kernel (q,p) ∂ν) ∂law T := integral_integral_swap hi
    _ = _ := integral_congr_ae ((law_ae T).mono fun p hp => right p hp)

private theorem latent_correlation {T : ℝ} (hT : 0 < T) :
    pearson (law T) Prod.fst Prod.snd =
      12 * (∫ x in unit, ∫ y in unit, cdf T x y) - 3 := by
  let := law_probability hT
  change pearson (law T) (coordinate true) (coordinate false) = _
  have hp (i : Bool) : MemLp (fun p => 1 - coordinate i p) 2 (law T) :=
    (memLp_const (1 : ℝ)).sub (coord_lp hT i)
  have hm (i : Bool) : ∫ p, (1 - coordinate i p) ∂law T = 1/2 := by
    rw [integral_sub (integrable_const _) ((coord_lp hT i).integrable (by norm_num)),
      integral_const, coord_mean hT]
    norm_num
  have hc : covariance (coordinate true) (coordinate false) (law T) =
      (∫ x in unit, ∫ y in unit, cdf T x y) - 1/4 := by
    rw [latent_integral hT]
    have hadd : covariance (fun p => 1 - coordinate true p) (fun p => 1 - coordinate false p)
        (law T) = covariance (coordinate true) (coordinate false) (law T) := by
      rw [covariance_const_sub_left ((coord_lp hT true).integrable (by norm_num)),
        covariance_const_sub_right ((coord_lp hT false).integrable (by norm_num)), neg_neg]
    rw [← hadd, covariance_eq_sub (hp true) (hp false), hm, hm, show (1/2:ℝ)*(1/2)=1/4 by norm_num]
    rfl
  rw [pearson, coord_variance hT, coord_variance hT, Real.mul_self_sqrt (by norm_num), hc]
  ring

private theorem scaled_cdf {T : ℝ} (hT : 0 < T) :
    (∫ x in unit, ∫ y in unit, cdf T x y) =
      (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T,
        D5.S3.Analytic.Probability.FrankCopula.L T x y) / T^3 := by
  have h (x y : ℝ) :
      cdf T x y = T⁻¹ * D5.S3.Analytic.Probability.FrankCopula.L T (T*x) (T*y) := by
    unfold cdf denominator w D5.S3.Analytic.Probability.FrankCopula.L
      D5.S3.Analytic.Probability.FrankCopula.oneSubExpNeg
    rw [ite_eq_right hT.ne']
    have hw : 1 - Real.exp (-T) ≠ 0 := (w_pos hT).ne'
    have he (a b c : ℝ) (hc : c ≠ 0) : (c-a*b)/c = 1-a*b/c := by
      field_simp
    rw [he _ _ _ hw]
    ring
  simp_rw [unit, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h,
    intervalIntegral.integral_const_mul]
  have hy (x : ℝ) : (∫ y in (0 : ℝ)..1, L T (T*x) (T*y)) =
      T⁻¹ * ∫ y in (0 : ℝ)..T, L T (T*x) y := by
    simpa using intervalIntegral.integral_comp_mul_left (L T (T*x)) (a := 0) (b := 1) hT.ne'
  simp_rw [hy, intervalIntegral.integral_const_mul]
  have hx : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..T, L T (T*x) y) =
      T⁻¹ * ∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, L T x y := by
    simpa using intervalIntegral.integral_comp_mul_left
      (fun x => ∫ y in (0 : ℝ)..T, L T x y) (a := 0) (b := 1) hT.ne'
  rw [hx]
  ring

private theorem debye_correlation {T : ℝ} (hT : 0 < T) :
    pearson (law T) Prod.fst Prod.snd = 1 - 12 * (T * S T - 2 * D5.S3.Analytic.Probability.FrankCopula.T T) / T^3 := by
  rw [latent_correlation hT, scaled_cdf hT,
    D5.S3.Analytic.Probability.FrankCopula.H_eq hT]
  field_simp
  ring

private theorem witness_latent_pos :
    0 < 1 - 12 * (witnessT * S witnessT - 2 * T witnessT) / witnessT^3 := by
  have h13 : (13 : ℝ) < ((20*logLower 2 : ℚ) : ℝ) := by exact_mod_cast parameter_rational.1
  have ht : 13 < witnessT := h13.trans_le parameter_bounds.1
  exact positive_debye (by linarith)

private theorem cast_debye_constants :
    (a : ℝ) = (∑ i ∈ Finset.range 32, 1 / ((i : ℝ)+1)^2) + 1/33 ∧
    (b : ℝ) = (∑ i ∈ Finset.range 32, 1 / ((i : ℝ)+1)^3) + 1/(2*32^2) := by
  constructor
  · rw [a, Rat.cast_add, Rat.cast_list_sum]
    norm_num [Finset.sum_range_succ, List.range, List.range.loop, List.sum_cons,
      List.map_map, Function.comp_def]
  · rw [b, Rat.cast_add, Rat.cast_list_sum]
    norm_num [Finset.sum_range_succ, List.range, List.range.loop, List.sum_cons,
      List.map_map, Function.comp_def]

private theorem witness_latent_upper :
    1 - 12 * (witnessT * S witnessT - 2 * T witnessT) / witnessT^3 < (919/1000 : ℝ) := by
  let t := witnessT
  let lo : ℝ := ((20 * logLower 2 : ℚ) : ℝ)
  let hi : ℝ := ((20 * logUpper 2 : ℚ) : ℝ)
  have ht : 0 < t := witnessT_pos
  have hlo : 0 < lo := by
    have h : (13 : ℝ) < lo := by
      dsimp [lo]
      exact_mod_cast parameter_rational.1
    linarith
  have hhi : 0 < hi := ht.trans_le parameter_bounds.2
  have ha : (0 : ℝ) ≤ a := by rw [cast_debye_constants.1]; positivity
  have hb : (0 : ℝ) ≤ b := by rw [cast_debye_constants.2]; positivity
  have h := finite_debye ht
  rw [← cast_debye_constants.1, ← cast_debye_constants.2] at h
  have boundA : 12*(a:ℝ)/hi^2 ≤ 12*(a:ℝ)/t^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos ht _) (by
      exact pow_le_pow_left₀ ht.le parameter_bounds.2 _)
  have boundB : 48*(b:ℝ)/t^3 ≤ 48*(b:ℝ)/lo^3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hlo _) (by
      exact pow_le_pow_left₀ hlo.le parameter_bounds.1 _)
  have hRat : 1 - 12*(a:ℝ)/hi^2 + 48*(b:ℝ)/lo^3 < (919/1000 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 latent_rational
    dsimp [lo, hi]
    push_cast at h ⊢
    exact h
  calc
    _ ≤ 1 - 12*(a:ℝ)/t^2 + 48*(b:ℝ)/t^3 := by
      have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12))
        (pow_nonneg ht.le 3)
      have he : 12*(t*(a:ℝ)-4*(b:ℝ))/t^3 = 12*(a:ℝ)/t^2 - 48*(b:ℝ)/t^3 := by
        field_simp
        ring
      rw [he] at h'
      linarith only [h']
    _ ≤ 1 - 12*(a:ℝ)/hi^2 + 48*(b:ℝ)/lo^3 := by linarith
    _ < _ := hRat

private theorem witness_gap :
    (1/2500 : ℝ) < pearson (law witnessT) (score indices threshold true) (score indices threshold false) -
      |pearson (law witnessT) Prod.fst Prod.snd| := by
  rw [debye_correlation witnessT_pos, abs_of_pos witness_latent_pos]
  linarith only [ordinal_witness, witness_latent_upper]

/-- The sixteen-category integer-scored witness strictly increases population Pearson correlation. -/
theorem result : ¬ claim := by
  intro h
  let := law_probability witnessT_pos
  have hi : indices.Nonempty := ⟨2, by decide⟩
  have hm : StrictMonoOn threshold (↑indices : Set ℕ) := by
    intro j _ k _ hjk
    unfold threshold
    have h' : (j : ℝ) < k := by exact_mod_cast hjk
    linarith
  specialize h witnessT (law witnessT) (law_isFrank witnessT_pos)
    indices indices threshold threshold hi hi hm hm (fun _ => grid_bounds) (fun _ => grid_bounds)
  linarith only [witness_gap, h, le_abs_self
    (pearson (law witnessT) (score indices threshold true) (score indices threshold false))]

end

end D5.S3.Analytic.Probability.FrankCopula.BarbieroNonInflationRefutation
