/- GID: D5/S3/Analytic/Interpolation/ProperTimeCriticalStability
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/ProperTimeCriticalStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: An inverse second moment yields logarithmic stability for the proper-time law. -/

import D5.S3.Analytic.Interpolation.ProperTimeMomentStability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper-time stability at the inverse second moment

Weight the cumulative local tail energy by the reciprocal squared distance
from the endpoint. Fubini reduces the cumulative mass terms to a single
negative moment, and weighted Cauchy–Schwarz gives a square-root logarithm.
-/

open MeasureTheory Set Filter Function Topology
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.ProperTimeMomentStability

noncomputable section

namespace D5.S3.Analytic.Interpolation.ProperTimeCriticalStability

namespace CriticalMass

private theorem integrate_cumulative_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {u : X → ℝ} (hu : Measurable u)
    {l r : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Icc l r)) :
    (∫ y in Icc l r, g y * μ.real (u ⁻¹' Iic y)) =
      ∫ x, (∫ y in Icc (max l (u x)) r, g y) ∂μ := by
  let ρ := volume.restrict (Icc l r)
  have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  let T : Set (ℝ × X) := {p | u p.2 ≤ p.1}
  let F (y : ℝ) (x : X) := T.indicator (fun p => g p.1) (y,x)
  have hT : MeasurableSet T := measurableSet_le (hu.comp measurable_snd) measurable_fst
  have hF : Integrable (uncurry F) (ρ.prod μ) :=
    (hg.comp_fst (ν := μ)).indicator hT
  have h1 (y : ℝ) : (∫ x, F y x ∂μ) = g y * μ.real (u ⁻¹' Iic y) := by
    have heq : (fun x => F y x) = (u ⁻¹' Iic y).indicator (fun _ => g y) := by
      funext x
      by_cases h : u x ≤ y <;> simp [F, T, indicator, h]
    rw [heq, integral_indicator (hu measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_comm]
  have h2 (x : X) : (∫ y, F y x ∂ρ) = ∫ y in Icc (max l (u x)) r, g y := by
    have heq : (fun y => F y x) = (Ici (u x)).indicator g := by
      funext y
      by_cases h : u x ≤ y <;> simp [F, T, indicator, h]
    rw [heq, integral_indicator measurableSet_Ici]
    dsimp [ρ]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici (u x) ∩ Icc l r = Icc (max l (u x)) r := by
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]
      tauto
    rw [hs]
  calc
    _ = ∫ y, (∫ x, F y x ∂μ) ∂ρ := integral_congr_ae (ae_of_all _ (fun _ => (h1 _).symm))
    _ = ∫ x, (∫ y, F y x ∂ρ) ∂μ := integral_integral_swap hF
    _ = _ := integral_congr_ae (ae_of_all _ h2)

private theorem cut_energy_weight {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∫ x in Icc l r, (2 : ℝ) * x ^ (-3 : ℝ) = l ^ (-2 : ℝ) - r ^ (-2 : ℝ) := by
  have hz : (0 : ℝ) ∉ Set.uIcc l r := by
    rw [uIcc_of_le hlr]
    exact fun hz => hl.not_ge hz.1
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    integral_rpow (Or.inr ⟨by norm_num, hz⟩)]
  rw [show (-3 : ℝ) + 1 = (-2 : ℝ) by norm_num]
  ring

private theorem weighted_mass_le_negative_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {u : X → ℝ} (hu : Measurable u)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hpos : ∀ᵐ x ∂μ, 0 < u x ∧ u x ≤ r)
    (hMoment : Integrable (fun x => (u x) ^ (-2 : ℝ)) μ) :
    r ^ (-2 : ℝ) * μ.real univ +
        (∫ y in Icc l r, (2 : ℝ) * y ^ (-3 : ℝ) * μ.real (u ⁻¹' Iic y)) ≤
      ∫ x, (u x) ^ (-2 : ℝ) ∂μ := by
  have hzero : (0 : ℝ) ∉ Set.uIcc l r := by
    rw [uIcc_of_le hlr]
    exact fun h => hl.not_ge h.1
  have hg : IntegrableOn (fun y => (2 : ℝ) * y ^ (-3 : ℝ)) (Icc l r) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _)
  rw [integrate_cumulative_mass μ hu hg]
  have heq : (fun x => ∫ y in Icc (max l (u x)) r, (2 : ℝ) * y ^ (-3 : ℝ)) =ᵐ[μ]
      (fun x => max l (u x) ^ (-2 : ℝ) - r ^ (-2 : ℝ)) := by
    filter_upwards [hpos] with x hx
    exact cut_energy_weight (hl.trans_le (le_max_left ..)) (max_le hlr hx.2)
  rw [integral_congr_ae heq]
  have hMax : Integrable (fun x => max l (u x) ^ (-2 : ℝ)) μ := by
    have hm : Measurable (fun x => max l (u x) ^ (-2 : ℝ)) := by
      have he : (fun x => max l (u x) ^ (-2 : ℝ)) = fun x => ((max l (u x)) ^ 2)⁻¹ := by
        funext x
        rw [Real.rpow_neg (hl.le.trans (le_max_left ..)), Real.rpow_two]
      rw [he]
      exact ((measurable_const.max hu).pow_const 2).inv
    refine Integrable.of_bound hm.aestronglyMeasurable
      (l ^ (-2 : ℝ)) (ae_of_all _ (fun x => ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hl.le.trans (le_max_left ..)) _)]
    exact Real.rpow_le_rpow_of_nonpos hl (le_max_left ..) (by norm_num)
  rw [integral_sub hMax (integrable_const _), integral_const, smul_eq_mul, mul_comm (μ.real univ)]
  rw [← add_sub_assoc, add_comm (r ^ (-2 : ℝ) * μ.real univ), add_sub_cancel_right]
  refine integral_mono_ae hMax hMoment ?_
  filter_upwards [hpos] with x hx
  exact Real.rpow_le_rpow_of_nonpos hx.1 (le_max_right ..) (by norm_num)

end CriticalMass

namespace CriticalTriangle

private theorem swap_cumulative {l r : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc l r)) (hg : IntegrableOn g (Icc l r)) :
    IntegrableOn (fun y => g y * (∫ x in Icc l y, f x)) (Icc l r) ∧
      (∫ y in Icc l r, g y * (∫ x in Icc l y, f x)) =
        ∫ x in Icc l r, f x * (∫ y in Icc x r, g y) := by
  let ρ := volume.restrict (Icc l r)
  have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  let T : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let F (x y : ℝ) := T.indicator (fun p => f p.1 * g p.2) (x,y)
  have hT : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (uncurry F) (ρ.prod ρ) := (hf.mul_prod hg).indicator hT
  have innerRight (y : ℝ) (hy : y ∈ Icc l r) :
      (∫ x, F x y ∂ρ) = g y * (∫ x in Icc l y, f x) := by
    have heq : (fun x => F x y) = (Iic y).indicator (fun x => f x * g y) := by
      funext x
      by_cases h : x ≤ y <;> simp [F, T, indicator, h]
    rw [heq, integral_indicator measurableSet_Iic]
    dsimp [ρ]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hs : Iic y ∩ Icc l r = Icc l y := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hy.2⟩⟩
    rw [hs, integral_mul_const, mul_comm]
  have innerLeft (x : ℝ) (hx : x ∈ Icc l r) :
      (∫ y, F x y ∂ρ) = f x * (∫ y in Icc x r, g y) := by
    have heq : (fun y => F x y) = (Ici x).indicator (fun y => f x * g y) := by
      funext y
      by_cases h : x ≤ y <;> simp [F, T, indicator, h]
    rw [heq, integral_indicator measurableSet_Ici]
    dsimp [ρ]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici x ∩ Icc l r = Icc x r := by
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
    rw [hs, integral_const_mul]
  have hgE : IntegrableOn (fun y => g y * (∫ x in Icc l y, f x)) (Icc l r) := by
    apply hF.integral_prod_right.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    exact innerRight y hy
  refine ⟨hgE, ?_⟩
  calc
    _ = ∫ y, ∫ x, F x y ∂ρ ∂ρ := setIntegral_congr_fun measurableSet_Icc fun y hy =>
      (innerRight y hy).symm
    _ = ∫ x, ∫ y, F x y ∂ρ ∂ρ := (integral_integral_swap hF).symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc innerLeft

private theorem weighted_cumulative {l r c : ℝ} {f g w : ℝ → ℝ}
    (hf : IntegrableOn f (Icc l r)) (hg : IntegrableOn g (Icc l r))
    (hfw : IntegrableOn (fun x => f x * w x) (Icc l r))
    (hw : ∀ x ∈ Icc l r, w x = c + ∫ y in Icc x r, g y) :
    (∫ x in Icc l r, f x * w x) =
      c * (∫ x in Icc l r, f x) + ∫ y in Icc l r, g y * (∫ x in Icc l y, f x) := by
  let q (x : ℝ) := f x * (∫ y in Icc x r, g y)
  have heq (x : ℝ) (hx : x ∈ Icc l r) :
      f x * w x = f x * c + q x := by
    rw [hw x hx, mul_add]
  have hq : IntegrableOn q (Icc l r) := by
    apply (hfw.sub (hf.mul_const c)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    change f x * w x - f x * c = q x
    rw [heq x hx, add_sub_cancel_left]
  calc
    _ = ∫ x in Icc l r, f x*c + q x := setIntegral_congr_fun measurableSet_Icc heq
    _ = _ := by
      rw [integral_add (hf.mul_const c) hq, integral_mul_const, mul_comm (∫ x in Icc l r, f x),
        (swap_cumulative hf hg).2]

end CriticalTriangle

namespace CriticalWeightedEnergy

private theorem energy_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u : X → ℝ} (hu : Measurable u)
    {l r A B : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hB : 0 ≤ B)
    (hpos : ∀ᵐ x ∂μ, 0 < u x ∧ u x ≤ r)
    (hMoment : Integrable (fun x => (u x) ^ (-2 : ℝ)) μ)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc l r))
    (hfw : IntegrableOn (fun x => f x * x ^ (-2 : ℝ)) (Icc l r))
    (hE : ∀ y ∈ Icc l r, (∫ x in Icc l y, f x) ≤ A + B * μ.real (u ⁻¹' Iic y)) :
    (∫ x in Icc l r, f x * x ^ (-2 : ℝ)) ≤
      A * l ^ (-2 : ℝ) + B * (∫ x, (u x) ^ (-2 : ℝ) ∂μ) := by
  let g (y : ℝ) := (2 : ℝ) * y ^ (-3 : ℝ)
  let m (y : ℝ) := μ.real (u ⁻¹' Iic y)
  have hz : (0 : ℝ) ∉ Set.uIcc l r := by
    rw [uIcc_of_le hlr]
    exact fun h => hl.not_ge h.1
  have hg : IntegrableOn g (Icc l r) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr hz)).const_mul _)
  have hg_nonneg (y : ℝ) (hy : y ∈ Icc l r) : 0 ≤ g y :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (hl.le.trans hy.1) _)
  have hm : Measurable m := Monotone.measurable fun _ _ h =>
    measureReal_mono (preimage_mono (Iic_subset_Iic.mpr h))
  have hgm : IntegrableOn (fun y => g y * m y) (Icc l r) := by
    refine (hg.mul_const (μ.real univ)).mono' (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    have hnn : 0 ≤ g y * m y := mul_nonneg (hg_nonneg y hy) measureReal_nonneg
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (hg_nonneg y hy)
  have hgE' : IntegrableOn (fun y => g y * (A + B * m y)) (Icc l r) := by
    apply ((hg.mul_const A).add (hgm.const_mul B)).congr
    filter_upwards with y
    change g y * A + B * (g y * m y) = g y * (A + B * m y)
    ring
  have h0 : (∫ y in Icc l r, g y * (∫ x in Icc l y, f x)) ≤
      A * (∫ y in Icc l r, g y) + B * (∫ y in Icc l r, g y * m y) := by
    calc
      _ ≤ ∫ y in Icc l r, g y * (A + B * m y) := by
        exact setIntegral_mono_on (CriticalTriangle.swap_cumulative hf hg).1 hgE' measurableSet_Icc (fun y hy =>
          mul_le_mul_of_nonneg_left (hE y hy) (hg_nonneg y hy))
      _ = _ := by
        have heq : (fun y => g y * (A + B * m y)) =
            fun y => A * g y + B * (g y * m y) := by
          funext y
          ring
        rw [heq, integral_add (hg.const_mul A) (hgm.const_mul B),
          integral_const_mul (f := g), integral_const_mul (f := fun y => g y * m y)]
  have hM := CriticalMass.weighted_mass_le_negative_moment μ hu hl hlr hpos hMoment
  have hEr : (∫ x in Icc l r, f x) ≤ A + B * μ.real univ :=
    (hE r ⟨hlr, le_rfl⟩).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) (subset_univ _)) hB))
  have hgw : (∫ y in Icc l r, g y) = l ^ (-2 : ℝ) - r ^ (-2 : ℝ) :=
    CriticalMass.cut_energy_weight hl hlr
  rw [hgw] at h0
  rw [CriticalTriangle.weighted_cumulative hf hg hfw (fun x hx => by
    rw [CriticalMass.cut_energy_weight (hl.trans_le hx.1) hx.2]
    ring)]
  have hrw := Real.rpow_nonneg (hl.le.trans hlr) (-2 : ℝ)
  have hL := mul_le_mul_of_nonneg_left hEr hrw
  have hR := mul_le_mul_of_nonneg_left hM hB
  change B * (r ^ (-2 : ℝ) * μ.real univ + ∫ y in Icc l r, g y * m y) ≤ _ at hR
  linarith only [h0, hL, hR]

end CriticalWeightedEnergy

private theorem inverse_measure_negative_moment {a b : ℝ} (ha : 0 < a)
    (Q : Measure (Icc a b)) {f : Icc a b → ℝ}
    (hf : Integrable f Q) (hn : ∀ x, 0 ≤ f x) :
    Integrable f (inverseMeasure Q) ∧
      (∫ x, f x ∂inverseMeasure Q) ≤ a⁻¹ * (∫ x, f x ∂Q) := by
  have hm : Measurable (fun x : Icc a b => x.1⁻¹) := by fun_prop
  have hi : Integrable (fun x => x.1⁻¹ * f x) Q := by
    refine (hf.const_mul a⁻¹).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inverse_nonneg ha x) (hn x))]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (ha.trans_le x.2.1) ha).2 x.2.1) (hn x)
  refine ⟨?_, ?_⟩
  · unfold inverseMeasure
    apply (integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (inverse_nonneg ha _), mul_comm] using hi
  · rw [integral_inverseMeasure ha, ← integral_const_mul]
    exact integral_mono hi (hf.const_mul _) fun x =>
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ (ha.trans_le x.2.1) ha).2 x.2.1) (hn x)

private theorem critical_weighted_tail_energy_le {a b δ ε M : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδL : δ ≤ b - a) (he : 0 ≤ ε)
    (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hObs : ∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε)
    (hPos₁ : ∀ᵐ w ∂Q₁, a < w.1) (hPos₂ : ∀ᵐ w ∂Q₂, a < w.1)
    (hi₁ : Integrable (fun w => (w.1 - a) ^ (-2 : ℝ)) Q₁)
    (hi₂ : Integrable (fun w => (w.1 - a) ^ (-2 : ℝ)) Q₂)
    (hM₁ : (∫ w, (w.1 - a) ^ (-2 : ℝ) ∂Q₁) ≤ M)
    (hM₂ : (∫ w, (w.1 - a) ^ (-2 : ℝ) ∂Q₂) ≤ M) :
    IntegrableOn (fun x => (weightedTail Q₁ (a + x) - weightedTail Q₂ (a + x)) ^ 2 *
      x ^ (-2 : ℝ)) (Icc δ (b - a)) ∧
    (∫ x in Icc δ (b - a),
        (weightedTail Q₁ (a + x) - weightedTail Q₂ (a + x)) ^ 2 * x ^ (-2 : ℝ)) ≤
      (2 * ε ^ 2 / a) * δ ^ (-2 : ℝ) + (6 * M / a) * ε := by
  let μ := inverseMeasure Q₁
  let ν := inverseMeasure Q₂
  let : IsFiniteMeasure μ := finite_inverseMeasure ha Q₁
  let : IsFiniteMeasure ν := finite_inverseMeasure ha Q₂
  let u (w : Icc a b) := w.1 - a
  let f (x : ℝ) := (tail μ (a + x) - tail ν (a + x)) ^ 2
  have hu : Measurable u := measurable_subtype_coe.sub_const _
  have hf_meas : Measurable f := by
    exact (((tail_measurable μ).sub (tail_measurable ν)).comp (measurable_const.add measurable_id)).pow_const 2
  have hf (x : ℝ) : ‖f x‖ ≤ (μ.real univ + ν.real univ) ^ 2 := by
    have ht : |tail μ (a+x) - tail ν (a+x)| ≤ μ.real univ + ν.real univ := by
      have h := abs_sub_le (tail μ (a+x)) 0 (tail ν (a+x))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (tail_nonneg μ _),
        abs_of_nonneg (tail_nonneg ν _)] at h
      exact h.trans (add_le_add (tail_le μ _) (tail_le ν _))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (tail μ (a+x) - tail ν (a+x))]
    exact sq_le_sq₀ (abs_nonneg _) (add_nonneg measureReal_nonneg measureReal_nonneg) |>.2 ht
  let ρ := volume.restrict (Icc δ (b - a))
  let : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  have hf_int : Integrable f ρ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable _ (ae_of_all _ hf)
  have hzero : (0 : ℝ) ∉ uIcc δ (b - a) := by
    rw [uIcc_of_le hδL]
    exact fun h => hδ.not_ge h.1
  have hw : Integrable (fun x => x ^ (-2 : ℝ)) ρ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδL).1
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero))
  have hfw : Integrable (fun x => f x * x ^ (-2 : ℝ)) ρ := by
    refine (hw.const_mul ((μ.real univ + ν.real univ) ^ 2)).mono'
      (hf_meas.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc δ (b - a)) measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hδ.le.trans hx.1) _)]
    exact mul_le_mul_of_nonneg_right (hf x) (Real.rpow_nonneg (hδ.le.trans hx.1) _)
  have hmoment_nonneg (w : Icc a b) : 0 ≤ (u w) ^ (-2 : ℝ) :=
    Real.rpow_nonneg (sub_nonneg.mpr w.2.1) _
  have hμ := inverse_measure_negative_moment ha Q₁ hi₁ hmoment_nonneg
  have hν := inverse_measure_negative_moment ha Q₂ hi₂ hmoment_nonneg
  have hmass : (∫ w, (u w) ^ (-2 : ℝ) ∂(μ + ν)) ≤ 2 * M / a := by
    rw [integral_add_measure hμ.1 hν.1, div_eq_mul_inv]
    have h₁ := hμ.2.trans (mul_le_mul_of_nonneg_left hM₁ (inv_nonneg.mpr ha.le))
    have h₂ := hν.2.trans (mul_le_mul_of_nonneg_left hM₂ (inv_nonneg.mpr ha.le))
    linarith only [h₁, h₂]
  have hpos : ∀ᵐ w ∂(μ + ν), 0 < u w ∧ u w ≤ b - a := by
    have lift (Q : Measure (Icc a b)) (h : ∀ᵐ w ∂Q, a < w.1) :
        ∀ᵐ w ∂inverseMeasure Q, 0 < u w ∧ u w ≤ b - a := by
      apply (withDensity_absolutelyContinuous Q _).ae_le
      filter_upwards [h] with w hw
      exact ⟨sub_pos.mpr hw, sub_le_sub_right w.2.2 _⟩
    exact ae_add_measure_iff.mpr ⟨lift Q₁ hPos₁, lift Q₂ hPos₂⟩
  have hab : a ≤ b := by linarith
  have hMean := (weighted_first_moment ha Q₁).trans (weighted_first_moment ha Q₂).symm
  have hStop : ∀ t ∈ Icc a b, |stopLoss μ t - stopLoss ν t| ≤ ε := by
    simpa only [μ, ν, ← survival_eq ha] using hObs
  have hCentered := centered_mass_bound ha μ ν hMean (hStop a ⟨le_rfl, hab⟩)
  have hE (y : ℝ) (hy : y ∈ Icc δ (b-a)) :
      (∫ x in Icc δ y, f x) ≤ 2 * ε ^ 2 / a + 3 * ε * (μ + ν).real (u ⁻¹' Iic y) := by
    have hL : a + δ ≤ a + y := add_le_add_right hy.1 a
    let d (t : ℝ) := (tail μ t - tail ν t)^2
    have hShift : (∫ x in Icc δ y, f x) = ∫ t in Icc (a+δ) (a+y), d t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1]
      change (∫ x in δ..y, d (a+x)) = _
      rw [intervalIntegral.integral_comp_add_left, intervalIntegral.integral_of_le hL,
        ← integral_Icc_eq_integral_Ioc]
    have hY : a + y ≤ b := by linarith [hy.2]
    have hstop := local_energy_le hL μ ν (fun t ht => hStop t
      ⟨(le_add_of_nonneg_right hδ.le).trans ht.1, ht.2.trans hY⟩)
    have hleft := centered_tail_bound (t := a + δ) μ ν hCentered
    have hright := centered_tail_bound (t := a + y) μ ν hCentered
    have hsmall (q : Measure (Icc a b)) [IsFiniteMeasure q] :
        q.real (Subtype.val ⁻¹' Iic (a + δ)) ≤ q.real (Subtype.val ⁻¹' Iic (a + y)) :=
      measureReal_mono (preimage_mono (Iic_subset_Iic.mpr hL))
    have hcell (q : Measure (Icc a b)) [IsFiniteMeasure q] :
        q.real (Subtype.val ⁻¹' Ioc (a + δ) (a + y)) ≤
          q.real (Subtype.val ⁻¹' Iic (a + y)) :=
      measureReal_mono (preimage_mono Ioc_subset_Iic_self)
    have hset : u ⁻¹' Iic y = Subtype.val ⁻¹' Iic (a + y) := by
      ext w
      change w.1 - a ≤ y ↔ w.1 ≤ a + y
      rw [sub_le_iff_le_add, add_comm]
    rw [hShift, hset, measureReal_add_apply]
    refine hstop.trans ?_
    convert mul_le_mul_of_nonneg_left (show
      |tail μ (a + δ) - tail ν (a + δ)| + |tail μ (a + y) - tail ν (a + y)| +
          μ.real (Subtype.val ⁻¹' Ioc (a + δ) (a + y)) +
          ν.real (Subtype.val ⁻¹' Ioc (a + δ) (a + y)) ≤
        2 * (ε/a) + 3 * (μ.real (Subtype.val ⁻¹' Iic (a + y)) +
          ν.real (Subtype.val ⁻¹' Iic (a + y))) by
      linarith only [hleft, hright, hsmall μ, hsmall ν, hcell μ, hcell ν]) he using 1
    ring
  have h := CriticalWeightedEnergy.energy_le (μ + ν) hu hδ hδL
    (show 0 ≤ 3 * ε by positivity) hpos (hμ.1.add_measure hν.1) hf_int hfw hE
  simp_rw [weightedTail_eq_tail_inverse ha]
  refine ⟨hfw, h.trans (by
    have hMul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 3 * ε by positivity)
    convert add_le_add_left hMul (2 * ε ^ 2 / a * δ ^ (-2 : ℝ)) using 1 <;> ring)⟩

private theorem singular_tail_cauchy_schwarz {δ L : ℝ}
    (hδ : 0 < δ) (hδL : δ ≤ L) {H : ℝ → ℝ} (hH : Measurable H)
    (hEnergy : IntegrableOn (fun x => H x ^ 2 * x ^ (-2 : ℝ)) (Icc δ L)) :
    IntegrableOn (fun x => |H x| * x ^ (-3 / 2 : ℝ)) (Icc δ L) ∧
      (∫ x in Icc δ L, |H x| * x ^ (-3 / 2 : ℝ)) ≤
        Real.sqrt (∫ x in Icc δ L, H x ^ 2 * x ^ (-2 : ℝ)) *
          Real.sqrt (Real.log (L / δ)) := by
  let ρ := volume.restrict (Icc δ L)
  let f (x : ℝ) := |H x| * x ^ (-1 : ℝ)
  let g (x : ℝ) := x ^ (-1 / 2 : ℝ)
  have hz : (0 : ℝ) ∉ uIcc δ L := by
    rw [uIcc_of_le hδL]
    exact fun hx => hδ.not_ge hx.1
  have hInv : Integrable (fun x : ℝ => x⁻¹) ρ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδL).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx h => hz (h ▸ hx)) continuous_id.continuousOn)
  have hG : (fun x => g x ^ 2) =ᵐ[ρ] (fun x => x⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc δ L) measurableSet_Icc] with x hx
    dsimp [g]
    rw [← Real.rpow_mul_natCast (hδ.le.trans hx.1)]
    norm_num [Real.rpow_neg_one]
  have hF : (fun x => f x ^ 2) =ᵐ[ρ] (fun x => H x ^ 2 * x ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc δ L) measurableSet_Icc] with x hx
    dsimp [f]
    rw [mul_pow, sq_abs, ← Real.rpow_mul_natCast (hδ.le.trans hx.1)]
    norm_num
  have hf_meas : Measurable f := (continuous_abs.measurable.comp hH).mul
    (measurable_id.pow_const _)
  have hg_meas : Measurable g := measurable_id.pow_const _
  have hf : MemLp f 2 ρ :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 (hEnergy.congr hF.symm)
  have hg : MemLp g 2 ρ :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).2 (hInv.congr hG.symm)
  have hfg : (fun x => f x * g x) =ᵐ[ρ] (fun x => |H x| * x ^ (-3 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc δ L) measurableSet_Icc] with x hx
    dsimp [f, g]
    rw [mul_assoc, ← Real.rpow_add (hδ.trans_le hx.1)]
    norm_num
  have hHolder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hn : ∀ᵐ x ∂ρ, 0 ≤ f x ∧ 0 ≤ g x := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc δ L) measurableSet_Icc] with x hx
    exact ⟨mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hδ.le.trans hx.1) _),
      Real.rpow_nonneg (hδ.le.trans hx.1) _⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ρ) hHolder
    (hn.mono fun _ hx => hx.1) (hn.mono fun _ hx => hx.2)
    (by simpa using hf) (by simpa using hg)
  have hlog : (∫ x : ℝ, x⁻¹ ∂ρ) = Real.log (L / δ) := by
    dsimp [ρ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδL,
      integral_inv_of_pos hδ (hδ.trans_le hδL)]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [integral_congr_ae hfg, integral_congr_ae hF, integral_congr_ae hG, hlog] at h
  exact ⟨(hf.integrable_mul hg).congr hfg, h⟩

private theorem critical_outer_tail_le {a b β δ ε M : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) (hδ : 0 < δ) (hδL : δ ≤ b - a) (he : 0 ≤ ε)
    (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hObs : ∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε)
    (hPos₁ : ∀ᵐ w ∂Q₁, a < w.1) (hPos₂ : ∀ᵐ w ∂Q₂, a < w.1)
    (hi₁ : Integrable (fun w => (w.1 - a) ^ (-2 : ℝ)) Q₁)
    (hi₂ : Integrable (fun w => (w.1 - a) ^ (-2 : ℝ)) Q₂)
    (hM₁ : (∫ w, (w.1 - a) ^ (-2 : ℝ) ∂Q₁) ≤ M)
    (hM₂ : (∫ w, (w.1 - a) ^ (-2 : ℝ) ∂Q₂) ≤ M) :
    (∫ x in Ioc δ (b - a), properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
      (β * b * (2 * a) ^ (-3 / 2 : ℝ)) *
        (2 * ε * δ ^ (-1 / 2 : ℝ) + b *
          Real.sqrt ((2 * ε ^ 2 / a) * δ ^ (-2 : ℝ) + (6 * M / a) * ε) *
            Real.sqrt (Real.log ((b - a) / δ))) := by
  let L := b - a
  let C := β * b * (2 * a) ^ (-3 / 2 : ℝ)
  let H (x : ℝ) := weightedTail Q₁ (a + x) - weightedTail Q₂ (a + x)
  have hb : 0 ≤ b := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hz : (0 : ℝ) ∉ uIcc δ L := by
    rw [uIcc_of_le hδL]
    exact fun hx => hδ.not_ge hx.1
  have hw : IntegrableOn (fun x => x ^ (-3 / 2 : ℝ)) (Icc δ L) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδL).1
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hz))
  have hw_le : (∫ x in Icc δ L, x ^ (-3 / 2 : ℝ)) ≤ 2 * δ ^ (-1 / 2 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδL,
      integral_rpow (Or.inr ⟨by norm_num, hz⟩)]
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
    have hpos := Real.rpow_nonneg (hδ.le.trans hδL) (-1 / 2 : ℝ)
    linarith
  let μ := inverseMeasure Q₁
  let ν := inverseMeasure Q₂
  let : IsFiniteMeasure μ := finite_inverseMeasure ha Q₁
  let : IsFiniteMeasure ν := finite_inverseMeasure ha Q₂
  have hHm : Measurable H := by
    simp_rw [H, weightedTail_eq_tail_inverse ha]
    exact ((tail_measurable μ).sub (tail_measurable ν)).comp
      (measurable_const.add measurable_id)
  obtain ⟨hSq, hEnergy⟩ := critical_weighted_tail_energy_le
    ha hδ hδL he Q₁ Q₂ hObs hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
  obtain ⟨hInt, hCS⟩ := singular_tail_cauchy_schwarz hδ hδL hHm hSq
  have hW := hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEnergy) (Real.sqrt_nonneg _))
  have hWhole := (near_proper_time_bound ha hβ (hδ.le.trans hδL) le_rfl
    (show (1 / 2 : ℝ) < 2 by norm_num) Q₁ Q₂ hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂).1
  rw [← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ x in Icc δ L, C * (ε * x ^ (-3 / 2 : ℝ) + b * (|H x| * x ^ (-3 / 2 : ℝ))) := by
      apply setIntegral_mono_on
        ((integrableOn_Icc_iff_integrableOn_Ioc).2
          (hWhole.mono_set (Ioc_subset_Ioc_left hδ.le)))
        (((hw.const_mul ε).add (hInt.const_mul b)).const_mul C) measurableSet_Icc
      intro x hx
      have hxpos := hδ.trans_le hx.1
      have ht : a + x ∈ Icc a b := ⟨by linarith, by linarith [hx.2]⟩
      have hT : |tail Q₁ (a + x) - tail Q₂ (a + x)| ≤ ε + b * |H x| := by
        have hEq : tail Q₁ (a + x) - tail Q₂ (a + x) =
            (survival Q₁ (a + x) - survival Q₂ (a + x)) + (a + x) * H x := by
          rw [tail_decomposition ha Q₁, tail_decomposition ha Q₂]
          dsimp [H]
          ring
        rw [hEq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (ha.le.trans ht.1)]
        exact add_le_add (hObs _ ht) (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
      have hJac := ProperTimeDerivative.norm_deriv_properTime_le ha hβ hxpos ht.2
      have hScale := mul_le_mul hT hJac (abs_nonneg _)
        (add_nonneg he (mul_nonneg hb (abs_nonneg _)))
      change |tail Q₁ (a + x) - tail Q₂ (a + x)| *
        |deriv (properTime a β) (a + x)| ≤ _
      calc
        _ ≤ (ε + b * |H x|) * (C * x ^ (-3 / 2 : ℝ)) := hScale
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = C * (ε * (∫ x in Icc δ L, x ^ (-3 / 2 : ℝ)) +
          b * (∫ x in Icc δ L, |H x| * x ^ (-3 / 2 : ℝ))) := by
      rw [integral_const_mul, integral_add (hw.const_mul ε) (hInt.const_mul b),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      have h₁ := mul_le_mul_of_nonneg_left hw_le he
      have h₂ := mul_le_mul_of_nonneg_left hW hb
      linarith only [h₁, h₂]

/-- A finite inverse second moment yields logarithmic stability at the critical index. -/
theorem proper_time_critical_tail_distance_le {a b β M : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 ≤ β) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ∀ (Q₁ Q₂ : Measure (Icc a b)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂],
      (∀ t ∈ Icc a b, |survival Q₁ t - survival Q₂ t| ≤ ε) →
      (∀ᵐ w ∂Q₁, a < w.1) → (∀ᵐ w ∂Q₂, a < w.1) →
      Integrable (fun w => (w.1 - a) ^ (-2 : ℝ)) Q₁ →
      Integrable (fun w => (w.1 - a) ^ (-2 : ℝ)) Q₂ →
      (∫ w, (w.1 - a) ^ (-2 : ℝ) ∂Q₁) ≤ M →
      (∫ w, (w.1 - a) ^ (-2 : ℝ) ∂Q₂) ≤ M →
      IntegrableOn (properTimeTailDistanceDensity β Q₁ Q₂) (Ioc 0 (b - a)) ∧
      (∫ x in Ioc 0 (b - a), properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
        C * (Real.sqrt ε * (1 + Real.sqrt (Real.log (1 / ε)))) := by
  let L := b - a
  let K := β * b * (2 * a) ^ (-3 / 2 : ℝ)
  let A := 2 * M * K * L ^ (3 / 2 : ℝ) / (3 / 2)
  let B := K * (2 * L ^ (-1 / 2 : ℝ))
  let E := 2 / a * L ^ (-2 : ℝ) + 6 * M / a
  let F := K * b * Real.sqrt E
  have hL : 0 < L := sub_pos.mpr hab
  have hb := (ha.trans hab).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨A + B + F, by positivity, ?_⟩
  intro ε he he₁ Q₁ Q₂ _ _ hObs hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
  let δ := L * ε ^ (1 / 3 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδL : δ ≤ L :=
    mul_le_of_le_one_right hL.le (Real.rpow_le_one he.le he₁ (by norm_num))
  have hHalf : (1 / 2 : ℝ) < 2 := by norm_num
  have near d (hd : 0 ≤ d) (hdL : d ≤ L) :=
    near_proper_time_bound ha hβ hd hdL hHalf Q₁ Q₂ hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
  have hInt := (near L hL.le le_rfl).1
  have hn := (near δ hδ.le hδL).2
  have hNear : (∫ x in Ioc 0 δ, properTimeTailDistanceDensity β Q₁ Q₂ x) ≤ A * Real.sqrt ε := by
    refine hn.trans_eq ?_
    rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
    have hδp : δ ^ (3 / 2 : ℝ) = L ^ (3 / 2 : ℝ) * Real.sqrt ε := by
      rw [show δ = L * ε ^ (1 / 3 : ℝ) from rfl, Real.mul_rpow hL.le (by positivity),
        ← Real.rpow_mul he.le, Real.sqrt_eq_rpow]
      norm_num
    rw [hδp]
    dsimp [A, K]
    ring
  have hErr (k j q : ℝ) (hk : k + (1 / 3) * j = q) :
      ε ^ k * δ ^ j = L ^ j * ε ^ q := by
    rw [show δ = L * ε ^ (1 / 3 : ℝ) from rfl, Real.mul_rpow hL.le (by positivity),
      ← Real.rpow_mul he.le, ← mul_assoc, mul_comm (ε ^ k) (L ^ j), mul_assoc,
      ← Real.rpow_add he, hk]
  have hErr₁ : ε * δ ^ (-1 / 2 : ℝ) ≤ L ^ (-1 / 2 : ℝ) * Real.sqrt ε := by
    conv_lhs => rw [← Real.rpow_one ε, hErr 1 (-1 / 2) (5 / 6) (by norm_num)]
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL.le (-1 / 2 : ℝ))
    exact Real.rpow_le_rpow_of_exponent_ge (y := 5 / 6) (z := 1 / 2) he he₁ (by norm_num)
  have hErr₂ : ε ^ 2 * δ ^ (-2 : ℝ) ≤ L ^ (-2 : ℝ) * ε := by
    rw [← Real.rpow_two ε, hErr 2 (-2) (4 / 3) (by norm_num)]
    conv_rhs => rw [← Real.rpow_one ε]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL.le (-2 : ℝ))
    exact Real.rpow_le_rpow_of_exponent_ge (y := 4 / 3) (z := 1) he he₁ (by norm_num)
  have hEnergy : 2 * ε ^ 2 / a * δ ^ (-2 : ℝ) + 6 * M / a * ε ≤ E * ε := by
    calc
      _ = (2 / a) * (ε ^ 2 * δ ^ (-2 : ℝ)) + 6 * M / a * ε := by ring
      _ ≤ (2 / a) * (L ^ (-2 : ℝ) * ε) + 6 * M / a * ε :=
        add_le_add_left (mul_le_mul_of_nonneg_left hErr₂ (show 0 ≤ 2 / a by positivity)) _
      _ = _ := by dsimp [E]; ring
  have hLog : Real.log (L / δ) ≤ Real.log (1 / ε) := by
    have heδ : ε ≤ ε ^ (1 / 3 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    apply Real.log_le_log (div_pos hL hδ)
    change L / (L * ε ^ (1 / 3 : ℝ)) ≤ 1 / ε
    rw [div_mul_eq_div_div, div_self hL.ne']
    exact one_div_le_one_div_of_le he heδ
  have hOuter : (∫ x in Ioc δ L, properTimeTailDistanceDensity β Q₁ Q₂ x) ≤
      B * Real.sqrt ε + F * (Real.sqrt ε * Real.sqrt (Real.log (1 / ε))) := by
    have h := critical_outer_tail_le ha hβ hδ hδL he.le Q₁ Q₂
      hObs hPos₁ hPos₂ hi₁ hi₂ hM₁ hM₂
    refine h.trans ?_
    change K * (2 * ε * δ ^ (-1 / 2 : ℝ) + b * _ * _) ≤ _
    calc
      _ ≤ K * (2 * (L ^ (-1 / 2 : ℝ) * Real.sqrt ε) +
          b * Real.sqrt (E * ε) * Real.sqrt (Real.log (1 / ε))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply add_le_add
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hErr₁ (by norm_num)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEnergy) hb)
            (Real.sqrt_le_sqrt hLog) (Real.sqrt_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _))
      _ = _ := by
        rw [Real.sqrt_mul (by dsimp [E]; positivity : 0 ≤ E)]
        dsimp [B, F]
        ring
  refine ⟨hInt, ?_⟩
  have hSplit := Ioc_union_Ioc_eq_Ioc hδ.le hδL
  have hDis : Disjoint (Ioc 0 δ) (Ioc δ L) := Ioc_disjoint_Ioc_of_le le_rfl
  change (∫ x in Ioc 0 L, properTimeTailDistanceDensity β Q₁ Q₂ x) ≤ _
  rw [← hSplit, setIntegral_union hDis measurableSet_Ioc (near δ hδ.le hδL).1
    (hInt.mono_set (Ioc_subset_Ioc_left hδ.le))]
  refine (add_le_add hNear hOuter).trans ?_
  have hε := Real.sqrt_nonneg ε
  have hℓ := Real.sqrt_nonneg (Real.log (1 / ε))
  nlinarith only [mul_nonneg hF hε, mul_nonneg (mul_nonneg hA hε) hℓ,
    mul_nonneg (mul_nonneg hB hε) hℓ]

end D5.S3.Analytic.Interpolation.ProperTimeCriticalStability
