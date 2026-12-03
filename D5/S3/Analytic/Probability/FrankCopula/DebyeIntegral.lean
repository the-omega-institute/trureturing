/- GID: D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/FrankCopula/DebyeIntegral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positive-parameter Frank logarithm integrates to the first two Debye moments. -/

/-
Copyright (c) 2026 Marcus Rockel. All rights reserved.
Released under Apache 2.0 as described in docs/reports/licenses/rockel-copula/LICENSE.txt.
Author: Marcus Rockel

Adapted from Corrram/copula at fe53ea2f3e6af41da8541e7d0aa2edc38ed0dcc8.
Sources: SpearmanRhoFrankCalculus.lean, SpearmanRhoFrankCore.lean,
and the bound and integrability material from KendallTauFrankDebye.lean and DebyeTwo.lean.
Modifications: namespace, direct Mathlib imports, private helpers and local integrand bounds.
Retire this port when the pinned Mathlib provides the equivalent positive-parameter
double-integral identity under the same hypotheses.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace D5.S3.Analytic.Probability.FrankCopula

private theorem intervalIntegrable_of_bound {g : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, 0 < x → x ≤ θ → |g x| ≤ M) : IntervalIntegrable g volume 0 θ := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
    hg.aestronglyMeasurable ?_
  rw [uIoc_of_le hθ.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hM x hx.1 hx.2

private theorem intervalIntegrable_debye_integrand {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t => t / (Real.exp t - 1)) volume 0 x := by
  refine intervalIntegrable_of_bound hx (by fun_prop) 1 fun t ht _ => ?_
  have he : 0 < Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  rw [abs_of_nonneg (div_nonneg ht.le he.le), div_le_one he]
  linarith [Real.add_one_le_exp t]

private theorem intervalIntegrable_debyeTwo_integrand {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t => t ^ 2 / (Real.exp t - 1)) volume 0 x := by
  have h := (intervalIntegrable_debye_integrand hx).mul_continuousOn
    (g := fun t : ℝ => t) continuous_id.continuousOn
  refine h.congr fun t _ => ?_
  rw [div_mul_eq_mul_div]
  ring_nf

/-- `oneSubExpNeg x = 1 - e^{-x}`. -/
noncomputable def oneSubExpNeg (x : ℝ) : ℝ := 1 - Real.exp (-x)

/-- `L θ x y = -log (1 - oneSubExpNeg x * oneSubExpNeg y / oneSubExpNeg θ)`, i.e. `θ` times Frank's cdf at `(x/θ, y/θ)`. -/
noncomputable def L (θ x y : ℝ) : ℝ := -Real.log (1 - oneSubExpNeg x * oneSubExpNeg y / oneSubExpNeg θ)

/-- The `θ`-derivative of `L θ x y`. -/
private noncomputable def f (x y s : ℝ) : ℝ := Real.exp (-s) * (1 / oneSubExpNeg s - 1 / (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y))

private theorem w_pos {x : ℝ} (hx : 0 < x) : 0 < oneSubExpNeg x := by
  have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  unfold oneSubExpNeg; linarith

private theorem w_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oneSubExpNeg x := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  unfold oneSubExpNeg; linarith

private theorem w_lt_one (x : ℝ) : oneSubExpNeg x < 1 := by
  have := Real.exp_pos (-x)
  unfold oneSubExpNeg; linarith

private theorem w_mono {x y : ℝ} (h : x ≤ y) : oneSubExpNeg x ≤ oneSubExpNeg y := by
  have := Real.exp_le_exp.mpr (neg_le_neg h)
  unfold oneSubExpNeg; linarith

private theorem sub_pos' {θ x y : ℝ} (hθ : 0 < θ) (hxθ : x ≤ θ) (hy : 0 ≤ y) :
    0 < oneSubExpNeg θ - oneSubExpNeg x * oneSubExpNeg y := by
  have h1 := w_pos hθ
  have h2 := w_mono hxθ
  have h3 := w_nonneg hy
  have h4 := w_lt_one y
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3, mul_pos h1 (sub_pos.mpr h4)]

private theorem hasDerivAt_w (s : ℝ) : HasDerivAt oneSubExpNeg (Real.exp (-s)) s := by
  have h := ((hasDerivAt_id s).neg.exp).const_sub 1
  refine h.congr_deriv ?_
  simp

private theorem hasDerivAt_L {x y s : ℝ} (hs : 0 < s) (hxs : x ≤ s) (hy : 0 ≤ y) :
    HasDerivAt (fun t => L t x y) (f x y s) s := by
  have hws := w_pos hs
  have hpos := sub_pos' hs hxs hy
  have hne : oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y ≠ 0 := hpos.ne'
  have hq : HasDerivAt (fun t => 1 - oneSubExpNeg x * oneSubExpNeg y / oneSubExpNeg t)
      (-((0 * oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y * Real.exp (-s)) / oneSubExpNeg s ^ 2)) s :=
    ((hasDerivAt_const s (oneSubExpNeg x * oneSubExpNeg y)).div (hasDerivAt_w s) hws.ne').const_sub 1
  have hq0 : 1 - oneSubExpNeg x * oneSubExpNeg y / oneSubExpNeg s ≠ 0 := by
    have : 1 - oneSubExpNeg x * oneSubExpNeg y / oneSubExpNeg s = (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y) / oneSubExpNeg s := by field_simp
    rw [this]; exact div_ne_zero hne hws.ne'
  have hl := (hq.log hq0).neg
  refine hl.congr_deriv ?_
  unfold f
  field_simp
  ring

private theorem L_left {x y : ℝ} (hx : 0 < x) : L x x y = y := by
  unfold L
  rw [mul_div_cancel_left₀ _ (w_pos hx).ne']
  unfold oneSubExpNeg
  rw [sub_sub_cancel, Real.log_exp, neg_neg]

private theorem L_right {x y : ℝ} (hy : 0 < y) : L y x y = x := by
  unfold L
  rw [mul_div_cancel_right₀ _ (w_pos hy).ne']
  unfold oneSubExpNeg
  rw [sub_sub_cancel, Real.log_exp, neg_neg]

private theorem L_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : L (max x y) x y = min x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]; exact L_right hy
  · rw [max_eq_left h, min_eq_right h]; exact L_left hx

private theorem continuousOn_f {x y a b : ℝ} (ha : 0 < a) (hxa : x ≤ a) (hy : 0 ≤ y) :
    ContinuousOn (f x y) (Icc a b) := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  have h1 := (w_pos hs0).ne'
  have h2 := (sub_pos' hs0 (hxa.trans hs.1) hy).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold f oneSubExpNeg at *
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.sub ?_ ?_)
  · exact continuousAt_const.div (by fun_prop) h1
  · exact continuousAt_const.div (by fun_prop) h2

private theorem L_eq_min_add_integral {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxθ : x ≤ θ)
    (hyθ : y ≤ θ) :
    L θ x y = min x y + ∫ s in (max x y)..θ, f x y s := by
  have hm : max x y ≤ θ := max_le hxθ hyθ
  have hm0 : 0 < max x y := lt_max_of_lt_left hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => L t x y)
    (f' := f x y) (a := max x y) (b := θ)
    (fun s hs => by
      rw [uIcc_of_le hm] at hs
      exact hasDerivAt_L (hm0.trans_le hs.1) ((le_max_left x y).trans hs.1) hy.le)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hm]
      exact continuousOn_f hm0 (le_max_left x y) hy.le)
  rw [h, L_max hx hy]
  ring

private theorem f_bounds {x y s : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hxs : x ≤ s) (hy0 : 0 ≤ y)
    (hys : y ≤ s) : -1 ≤ f x y s ∧ f x y s ≤ 0 := by
  have hg := w_pos hs
  have hpos := sub_pos' hs hxs hy0
  have hwx0 := w_nonneg hx0
  have hwy0 := w_nonneg hy0
  have hwx := w_mono hxs
  have hwy := w_mono hys
  have hc0 : 0 ≤ oneSubExpNeg x * oneSubExpNeg y := mul_nonneg hwx0 hwy0
  have hc1 : oneSubExpNeg x * oneSubExpNeg y ≤ oneSubExpNeg s * oneSubExpNeg s := mul_le_mul hwx hwy hwy0 hg.le
  have he : Real.exp (-s) + oneSubExpNeg s = 1 := by unfold oneSubExpNeg; ring
  have he0 := Real.exp_pos (-s)
  have key : f x y s = -(Real.exp (-s) * (oneSubExpNeg x * oneSubExpNeg y)) / (oneSubExpNeg s * (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y)) := by
    unfold f
    field_simp
    ring
  rw [key]
  have hden : 0 < oneSubExpNeg s * (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y) := mul_pos hg hpos
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg he0.le hc0]
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg he0.le hc0]) hden.le

/-- The inner integral: `∫₀^s dy / (oneSubExpNeg s - oneSubExpNeg x oneSubExpNeg y) = (s - x)/(e^{-x} - e^{-s})` for `0 ≤ x < s`. -/
private theorem inner_integral {x s : ℝ} (hx : 0 ≤ x) (hxs : x < s) :
    ∫ y in (0 : ℝ)..s, 1 / (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y) = (s - x) / (Real.exp (-x) - Real.exp (-s)) := by
  have hs : 0 < s := hx.trans_lt hxs
  set c := Real.exp (-x) - Real.exp (-s) with hc
  have hcpos : 0 < c := by
    have := Real.exp_lt_exp.mpr (neg_lt_neg hxs)
    linarith
  set α := oneSubExpNeg x with hα
  have hα0 : 0 ≤ α := w_nonneg hx
  have hden : ∀ y : ℝ, oneSubExpNeg s - α * oneSubExpNeg y = c + α * Real.exp (-y) := by
    intro y
    simp only [hc, hα, oneSubExpNeg]; ring
  have hpos : ∀ y : ℝ, 0 < c + α * Real.exp (-y) := fun y => by
    have := Real.exp_pos (-y)
    positivity
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun y => (y + Real.log (c + α * Real.exp (-y))) / c)
        (1 / (oneSubExpNeg s - α * oneSubExpNeg y)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => c + α * Real.exp (-y))
        (α * (Real.exp (-y) * -1)) y := by
      have := (((hasDerivAt_id y).neg.exp).const_mul α).const_add c
      simpa using this
    have h2 := ((hasDerivAt_id y).add (h1.log (hpos y).ne')).div_const c
    refine h2.congr_deriv ?_
    rw [hden y]
    have := (hpos y).ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun y : ℝ => 1 / (oneSubExpNeg s - α * oneSubExpNeg y)) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    intro y _
    refine ContinuousAt.continuousWithinAt ?_
    have : (fun y : ℝ => 1 / (oneSubExpNeg s - α * oneSubExpNeg y)) = fun y => 1 / (c + α * Real.exp (-y)) := by
      funext y; rw [hden y]
    rw [this]
    exact continuousAt_const.div (by fun_prop) (hpos y).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [neg_zero, Real.exp_zero, mul_one, zero_add]
  have h1 : c + α * Real.exp (-s) = Real.exp (-x) * oneSubExpNeg s := by
    simp only [hc, hα, oneSubExpNeg]; ring
  have h2 : c + α = oneSubExpNeg s := by simp only [hc, hα, oneSubExpNeg]; ring
  rw [h1, h2, Real.log_mul (Real.exp_pos _).ne' (w_pos hs).ne', Real.log_exp]
  field_simp
  ring

private theorem F_eq (s : ℝ) : (fun z : ℝ => z / (Real.exp (-(s - z)) - Real.exp (-s))) =
    fun z => Real.exp s * (z / (Real.exp z - 1)) := by
  funext z
  by_cases hz : z = 0
  · simp [hz]
  have hE : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE2 : Real.exp (-(s - z)) = Real.exp (-s) * Real.exp z := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE2]
  by_cases hz1 : Real.exp z - 1 = 0
  · have : Real.exp (-s) * Real.exp z - Real.exp (-s) = 0 := by
      have : Real.exp (-s) * Real.exp z - Real.exp (-s) = Real.exp (-s) * (Real.exp z - 1) := by
        ring
      rw [this, hz1, mul_zero]
    rw [this, hz1]; simp
  · have hpos := Real.exp_pos s
    have hpos' := Real.exp_pos (-s)
    have : Real.exp (-s) * Real.exp z - Real.exp (-s) ≠ 0 := by
      have : Real.exp (-s) * Real.exp z - Real.exp (-s) = Real.exp (-s) * (Real.exp z - 1) := by
        ring
      rw [this]; exact mul_ne_zero hpos'.ne' hz1
    field_simp
    linear_combination (-1) * hE

/-- Substitution `z = s - x` in the outer integral. -/
private theorem J_integral {s : ℝ} :
    ∫ x in (0 : ℝ)..s, (s - x) / (Real.exp (-x) - Real.exp (-s)) =
      Real.exp s * ∫ z in (0 : ℝ)..s, z / (Real.exp z - 1) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun z : ℝ => z / (Real.exp (-(s - z)) - Real.exp (-s))) (a := 0) (b := s) s
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [h, F_eq s, intervalIntegral.integral_const_mul]

private theorem intervalIntegrable_G {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun x : ℝ => (s - x) / (Real.exp (-x) - Real.exp (-s))) volume 0 s := by
  have h1 : IntervalIntegrable (fun z : ℝ => z / (Real.exp (-(s - z)) - Real.exp (-s)))
      volume 0 s := by
    rw [F_eq s]
    exact (intervalIntegrable_debye_integrand hs).const_mul _
  have h2 := h1.comp_sub_left s
  simp only [sub_sub_cancel, sub_self, sub_zero] at h2
  exact h2.symm

private theorem intervalIntegrable_inv {x s : ℝ} (hs : 0 < s) (hxs : x ≤ s) :
    IntervalIntegrable (fun y : ℝ => 1 / (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y)) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  rw [uIcc_of_le hs.le] at hy
  have h2 := (sub_pos' hs hxs hy.1).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold oneSubExpNeg at *
  exact continuousAt_const.div (by fun_prop) h2

/-- The key computation: `∫₀^s ∫₀^s f x y s dy dx = s²/(e^s - 1) - ∫₀^s t/(e^t - 1) dt`. -/
private theorem K_eq {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..s, ∫ y in (0 : ℝ)..s, f x y s =
      s ^ 2 / (Real.exp s - 1) - ∫ t in (0 : ℝ)..s, t / (Real.exp t - 1) := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({s} : Set ℝ) :=
    (Set.countable_singleton s).ae_notMem _
  have hstep : ∀ x ∈ Ioo (0 : ℝ) s, ∫ y in (0 : ℝ)..s, f x y s =
      s * (Real.exp (-s) / oneSubExpNeg s) - Real.exp (-s) * ((s - x) / (Real.exp (-x) - Real.exp (-s))) := by
    intro x hx
    have hfeq : ∀ y : ℝ, f x y s = Real.exp (-s) / oneSubExpNeg s - Real.exp (-s) * (1 / (oneSubExpNeg s - oneSubExpNeg x * oneSubExpNeg y)) := by
      intro y; unfold f; ring
    simp_rw [hfeq]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegrable_inv hs hx.2.le).const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, inner_integral hx.1.le hx.2]
    simp
  rw [intervalIntegral.integral_congr_ae (g := fun x => s * (Real.exp (-s) / oneSubExpNeg s) -
      Real.exp (-s) * ((s - x) / (Real.exp (-x) - Real.exp (-s))))]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegrable_G hs).const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, J_integral]
    have hs1 : Real.exp s - 1 ≠ 0 := by
      have := Real.add_one_lt_exp hs.ne'
      linarith
    have hE0 := (Real.exp_pos s).ne'
    have hw : 1 - (Real.exp s)⁻¹ ≠ 0 := by
      have : 1 - (Real.exp s)⁻¹ = (Real.exp s - 1) / Real.exp s := by field_simp
      rw [this]; exact div_ne_zero hs1 hE0
    simp only [smul_eq_mul, sub_zero, oneSubExpNeg, Real.exp_neg]
    field_simp
  · filter_upwards [hae] with x hx hxI
    rw [uIoc_of_le hs.le] at hxI
    exact hstep x ⟨hxI.1, lt_of_le_of_ne hxI.2 hx⟩

/-- The kernel `f x y s` restricted to `max x y ≤ s`. -/
private noncomputable def G (x y s : ℝ) : ℝ := if max x y ≤ s then f x y s else 0

private theorem measurable_G : Measurable (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) := by
  unfold G f oneSubExpNeg
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
    measurable_const

private theorem abs_G_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℝ) : |G x y s| ≤ 1 := by
  unfold G
  split_ifs with h
  · have hxs := (le_max_left x y).trans h
    have hys := (le_max_right x y).trans h
    have := f_bounds (hx.trans_le hxs) hx.le hxs hy.le hys
    rw [abs_le]
    exact ⟨this.1, by linarith [this.2]⟩
  · simp

private theorem G_nested (x y s : ℝ) :
    G x y s = if x ≤ s then (if y ≤ s then f x y s else 0) else 0 := by
  unfold G
  by_cases hx : x ≤ s <;> by_cases hy : y ≤ s <;> simp [hx, hy]

/-- Integral of a truncated function over `(0, θ]`, upper truncation. -/
private theorem integral_ite_le {θ s : ℝ} (hs : s ≤ θ) (Q : ℝ → ℝ) :
    ∫ x in Ioc 0 θ, (if x ≤ s then Q x else 0) = ∫ x in Ioc 0 s, Q x := by
  have h : (fun x => if x ≤ s then Q x else 0) = (Iic s).indicator Q := by
    funext x; simp [indicator_apply]
  rw [h, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hs⟩

/-- Integral of a truncated function over `(0, θ]`, lower truncation. -/
private theorem integral_ite_ge {θ m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ s in Ioc 0 θ, (if m ≤ s then g s else 0) = ∫ s in Ioc m θ, g s := by
  have h : (fun s => if m ≤ s then g s else 0) = (Ici m).indicator g := by
    funext x; simp [indicator_apply]
  rw [h, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rw [← integral_Icc_eq_integral_Ioc]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, hm.trans_le h1, h2⟩

private theorem integral_G_s {θ x y : ℝ} (hx : 0 < x) (hxθ : x ≤ θ) (hyθ : y ≤ θ) :
    ∫ s in Ioc 0 θ, G x y s = ∫ s in (max x y)..θ, f x y s := by
  unfold G
  rw [integral_ite_ge (lt_max_of_lt_left hx), intervalIntegral.integral_of_le (max_le hxθ hyθ)]

private theorem L_eq_min_add_G {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxθ : x ≤ θ) (hyθ : y ≤ θ) :
    L θ x y = min x y + ∫ s in Ioc 0 θ, G x y s := by
  rw [integral_G_s hx hxθ hyθ, L_eq_min_add_integral hx hy hxθ hyθ]

/-- Bounded measurable functions are integrable for the product of restricted Lebesgue measures. -/
private theorem integrable_prod_of_bdd {θ : ℝ} {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hb : ∀ p ∈ Ioc 0 θ ×ˢ Ioc 0 θ, |g p| ≤ M) :
    Integrable g ((volume.restrict (Ioc 0 θ)).prod (volume.restrict (Ioc 0 θ))) := by
  rw [Measure.prod_restrict]
  refine Measure.integrableOn_of_bounded (M := M) ?_ hg.aestronglyMeasurable ?_
  · rw [show (volume : Measure ℝ).prod volume = volume from rfl, Measure.volume_eq_prod,
      Measure.prod_prod]
    simp [Real.volume_Ioc, ENNReal.mul_eq_top]
  · rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Eventually.of_forall fun p hp => by simpa [Real.norm_eq_abs] using hb p hp

/-- The mean of `min x y` over `y ∈ (0, θ]`. -/
private theorem integral_min {θ x : ℝ} (hx : 0 ≤ x) (hxθ : x ≤ θ) :
    ∫ y in Ioc 0 θ, min x y = x * θ - x ^ 2 / 2 := by
  have hc : Continuous fun y : ℝ => min x y := continuous_const.min continuous_id
  rw [← intervalIntegral.integral_of_le (hx.trans hxθ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ y in (0 : ℝ)..x, min x y = ∫ y in (0 : ℝ)..x, y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx] at hy
    exact min_eq_right hy.2
  have h2 : ∫ y in x..θ, min x y = ∫ y in x..θ, x := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hxθ] at hy
    exact min_eq_left hy.1
  rw [h1, h2]
  simp
  ring

private theorem integral_min_min {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x in Ioc 0 θ, (x * θ - x ^ 2 / 2) = θ ^ 3 / 3 := by
  rw [← intervalIntegral.integral_of_le hθ,
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ => x * θ).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_div,
    integral_pow]
  ring

/-- The `y`-integral of the truncated kernel. -/
private noncomputable def h (θ x s : ℝ) : ℝ := ∫ y in Ioc 0 θ, G x y s

private theorem integrable_G_ys {θ x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ => G x p.1 p.2)
      ((volume.restrict (Ioc 0 θ)).prod (volume.restrict (Ioc 0 θ))) :=
  integrable_prod_of_bdd (M := 1)
    (measurable_G.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (x, p.1, p.2)))
    (fun p hp => abs_G_le hx hp.1.1 p.2)

private theorem integrable_h {θ : ℝ} :
    Integrable (fun p : ℝ × ℝ => h θ p.1 p.2)
      ((volume.restrict (Ioc 0 θ)).prod (volume.restrict (Ioc 0 θ))) := by
  have hm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.2 q.1.2) :=
    (measurable_G.comp
      (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2))).stronglyMeasurable
  have hm2 := hm.integral_prod_right' (ν := volume.restrict (Ioc 0 θ))
  refine integrable_prod_of_bdd (M := volume.real (Ioc 0 θ)) hm2.measurable ?_
  intro p hp
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 θ)
    (f := fun y => G p.1 y p.2) (C := 1) (by simp [Real.volume_Ioc])
    (fun y hy => by simpa [Real.norm_eq_abs] using abs_G_le hp.1.1 hy.1 p.2)
  simpa [h, Real.norm_eq_abs] using this

private theorem inner_swap {θ x : ℝ} (hx : 0 < x) :
    ∫ y in Ioc 0 θ, ∫ s in Ioc 0 θ, G x y s = ∫ s in Ioc 0 θ, h θ x s :=
  integral_integral_swap (f := fun y s => G x y s) (integrable_G_ys hx)

private theorem H_triple {θ : ℝ} (hθ : 0 < θ) :
    ∫ x in Ioc 0 θ, ∫ y in Ioc 0 θ, L θ x y =
      θ ^ 3 / 3 + ∫ s in Ioc 0 θ, ∫ x in Ioc 0 θ, h θ x s := by
  have step1 : ∀ x ∈ Ioc 0 θ, ∫ y in Ioc 0 θ, L θ x y =
      (x * θ - x ^ 2 / 2) + ∫ s in Ioc 0 θ, h θ x s := by
    intro x hx
    have e1 : ∫ y in Ioc 0 θ, L θ x y =
        ∫ y in Ioc 0 θ, (min x y + ∫ s in Ioc 0 θ, G x y s) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy =>
        L_eq_min_add_G hx.1 hy.1 hx.2 hy.2
    have hmin : Integrable (fun y => min x y) (volume.restrict (Ioc 0 θ)) :=
      (continuous_const.min continuous_id).integrableOn_Ioc
    have hI3 := (integrable_G_ys (θ := θ) hx.1).integral_prod_left
    rw [e1, integral_add hmin hI3, integral_min hx.1.le hx.2, inner_swap hx.1]
  rw [setIntegral_congr_fun measurableSet_Ioc step1]
  have ha : Integrable (fun x : ℝ => x * θ - x ^ 2 / 2) (volume.restrict (Ioc 0 θ)) :=
    (by fun_prop : Continuous fun x : ℝ => x * θ - x ^ 2 / 2).integrableOn_Ioc
  rw [integral_add ha (integrable_h (θ := θ)).integral_prod_left, integral_min_min hθ.le]
  congr 1
  exact integral_integral_swap (f := fun x s => h θ x s) (integrable_h (θ := θ))

private theorem integral_h {θ s : ℝ} (hsθ : s ≤ θ) :
    ∫ x in Ioc 0 θ, h θ x s = ∫ x in Ioc 0 s, ∫ y in Ioc 0 s, f x y s := by
  have hx : ∀ x : ℝ, h θ x s = if x ≤ s then ∫ y in Ioc 0 s, f x y s else 0 := by
    intro x
    unfold h
    by_cases hxs : x ≤ s
    · simp only [hxs, ↓reduceIte]
      have : ∀ y : ℝ, G x y s = if y ≤ s then f x y s else 0 := fun y => by
        simp [G_nested, hxs]
      simp_rw [this]
      exact integral_ite_le hsθ (fun y => f x y s)
    · simp only [hxs, ↓reduceIte]
      have : ∀ y : ℝ, G x y s = 0 := fun y => by simp [G_nested, hxs]
      simp [this]
  simp_rw [hx]
  exact integral_ite_le hsθ (fun x => ∫ y in Ioc 0 s, f x y s)

/-- `S θ = ∫₀^θ t/(e^t - 1) dt = θ D₁(θ)`. -/
noncomputable def S (θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, t / (Real.exp t - 1)

/-- `T θ = ∫₀^θ t²/(e^t - 1) dt = (θ²/2) D₂(θ)`. -/
noncomputable def T (θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, t ^ 2 / (Real.exp t - 1)

private theorem expm1_ne {s : ℝ} (hs : 0 < s) : Real.exp s - 1 ≠ 0 := by
  have := Real.add_one_lt_exp hs.ne'
  intro h; linarith

private theorem hasDerivAt_S {s : ℝ} (hs : 0 < s) : HasDerivAt S (s / (Real.exp s - 1)) s := by
  have hm : Measurable fun t : ℝ => t / (Real.exp t - 1) := by fun_prop
  have hc : ContinuousAt (fun t : ℝ => t / (Real.exp t - 1)) s :=
    continuousAt_id.div (by fun_prop) (expm1_ne hs)
  have hi := intervalIntegrable_debye_integrand hs
  have hf : StronglyMeasurableAtFilter (fun t : ℝ => t / (Real.exp t - 1)) (𝓝 s) volume :=
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
  exact intervalIntegral.integral_hasDerivAt_right hi hf hc

private theorem hasDerivAt_T {s : ℝ} (hs : 0 < s) : HasDerivAt T (s ^ 2 / (Real.exp s - 1)) s := by
  have hm : Measurable fun t : ℝ => t ^ 2 / (Real.exp t - 1) := by fun_prop
  have hc : ContinuousAt (fun t : ℝ => t ^ 2 / (Real.exp t - 1)) s :=
    (continuousAt_id.pow 2).div (by fun_prop) (expm1_ne hs)
  have hi := intervalIntegrable_debyeTwo_integrand hs
  have hf : StronglyMeasurableAtFilter (fun t : ℝ => t ^ 2 / (Real.exp t - 1)) (𝓝 s) volume :=
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
  exact intervalIntegral.integral_hasDerivAt_right hi hf hc

private theorem continuousOn_S {θ : ℝ} (hθ : 0 < θ) : ContinuousOn S (Icc 0 θ) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_debye_integrand hθ)
    (left_mem_uIcc (a := (0 : ℝ)) (b := θ))
  rwa [uIcc_of_le hθ.le] at h

private theorem continuousOn_T {θ : ℝ} (hθ : 0 < θ) : ContinuousOn T (Icc 0 θ) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_debyeTwo_integrand hθ)
    (left_mem_uIcc (a := (0 : ℝ)) (b := θ))
  rwa [uIcc_of_le hθ.le] at h

private theorem integral_S {θ : ℝ} (hθ : 0 < θ) : ∫ s in (0 : ℝ)..θ, S s = θ * S θ - T θ := by
  have hcont : ContinuousOn (fun s => s * S s - T s) (Icc 0 θ) :=
    (continuousOn_id.mul (continuousOn_S hθ)).sub (continuousOn_T hθ)
  have hSint : IntervalIntegrable S volume 0 θ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hθ.le]; exact continuousOn_S hθ
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hθ.le hcont
    (f' := S) (fun x hx => by
      have := (((hasDerivAt_id x).mul (hasDerivAt_S hx.1)).sub (hasDerivAt_T hx.1))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [id]
      ring) hSint
  rw [h]
  simp [S, T]

theorem H_eq {θ : ℝ} (hθ : 0 < θ) :
    ∫ x in (0 : ℝ)..θ, ∫ y in (0 : ℝ)..θ, L θ x y = θ ^ 3 / 3 - θ * S θ + 2 * T θ := by
  simp_rw [intervalIntegral.integral_of_le hθ.le]
  rw [H_triple hθ]
  have hK : ∀ s ∈ Ioc 0 θ, ∫ x in Ioc 0 θ, h θ x s =
      s ^ 2 / (Real.exp s - 1) - S s := by
    intro s hs
    rw [integral_h hs.2, ← intervalIntegral.integral_of_le hs.1.le]
    simp_rw [← intervalIntegral.integral_of_le hs.1.le]
    exact K_eq hs.1
  rw [setIntegral_congr_fun measurableSet_Ioc hK, ← intervalIntegral.integral_of_le hθ.le,
    intervalIntegral.integral_sub (intervalIntegrable_debyeTwo_integrand hθ)
      (by apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hθ.le]; exact continuousOn_S hθ),
    integral_S hθ]
  change θ ^ 3 / 3 + (T θ - (θ * S θ - T θ)) = _
  ring

private theorem exp_sub_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 := by
  linarith [Real.add_one_le_exp x]

private theorem integrand_bounds {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x / (Real.exp x - 1) ∧ x / (Real.exp x - 1) ≤ 1 := by
  have h := exp_sub_pos hx
  constructor
  · rw [le_div_iff₀ h, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [Real.one_sub_le_exp_neg x]
  · rw [div_le_one h]
    linarith [Real.add_one_le_exp x]

private noncomputable def mode (k : ℝ) (x : ℝ) : ℝ := Real.exp (-(k*x))

private theorem deriv_mode (k x : ℝ) : HasDerivAt (mode k) (-k * mode k x) x := by
  have h := (((hasDerivAt_id x).const_mul k).neg.exp)
  convert h using 1
  · rfl
  · simp [id, mode]
    ring

private theorem integrate_mode {k t : ℝ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..t, mode k x = (1 - mode k t) / k := by
  have hm : Continuous (mode k) := by unfold mode; fun_prop
  have hd : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -mode k x / k) (mode k x) x := by
    intro x _
    convert ((deriv_mode k x).neg.div_const k) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hm.intervalIntegrable 0 t)]
  simp [mode]
  ring

private theorem integrate_x_mode {k t : ℝ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..t, x * mode k x = 1 / k^2 - mode k t * (t/k + 1/k^2) := by
  have hm : Continuous (mode k) := by unfold mode; fun_prop
  have hd : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -(mode k x * (x/k + 1/k^2))) (x * mode k x) x := by
    intro x _
    convert ((deriv_mode k x).mul (((hasDerivAt_id x).div_const k).add_const (1/k^2))).neg using 1
    · rfl
    · simp only [id]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_id.mul hm).intervalIntegrable 0 t)]
  simp [mode]
  ring

private theorem integrate_sq_mode {k t : ℝ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..t, x^2 * mode k x = 2 / k^3 - mode k t * (t^2/k + 2*t/k^2 + 2/k^3) := by
  have hm : Continuous (mode k) := by unfold mode; fun_prop
  have hd : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => -(mode k x * (x^2/k + 2*x/k^2 + 2/k^3))) (x^2 * mode k x) x := by
    intro x _
    have hpoly := ((((hasDerivAt_id x).pow 2).div_const k).add
      (((hasDerivAt_id x).const_mul 2).div_const (k^2))).add_const (2/k^3)
    convert ((deriv_mode k x).mul hpoly).neg using 1
    · rfl
    · simp only [id, Pi.add_apply, Pi.pow_apply]
      norm_num
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((continuous_id.pow 2).mul hm).intervalIntegrable 0 t)]
  simp [mode]
  ring

private theorem geometry (n : ℕ) {x : ℝ} (hx : 0 < x) :
    1 / (Real.exp x - 1) =
      (∑ i ∈ Finset.range n, mode (i+1) x) + mode n x / (Real.exp x - 1) := by
  have hpos := exp_sub_pos hx
  induction n with
  | zero => simp [mode]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hm : mode ((n : ℝ) + 1) x * Real.exp x = mode n x := by
      rw [mode, ← Real.exp_add, mode]
      congr 1
      ring
    field_simp [hpos.ne'] at ih ⊢
    linear_combination ih - hm

-- The exponential correction at the first mode pays for the endpoint loss at mode 33.
/-- Thirty-two integrated exponential modes and explicit tail integrals bound the Debye difference. -/
theorem finite_debye {t : ℝ} (ht : 0 < t) :
    t * ((∑ i ∈ Finset.range 32, 1 / ((i : ℝ)+1)^2) + 1/33) -
      4 * ((∑ i ∈ Finset.range 32, 1 / ((i : ℝ)+1)^3) + 1/(2*32^2))
      ≤ t * S t - 2 * T t := by
  let f : ℕ → ℝ → ℝ := fun i x => x * mode ((i : ℝ)+1) x
  let g : ℕ → ℝ → ℝ := fun i x => x^2 * mode ((i : ℝ)+1) x
  have hf (i : ℕ) : Continuous (f i) := by unfold f mode; fun_prop
  have hg (i : ℕ) : Continuous (g i) := by unfold g mode; fun_prop
  have hf' : IntervalIntegrable (fun x => ∑ i ∈ Finset.range 32, f i x) volume 0 t :=
    (continuous_finsetSum _ fun i _ => hf i).intervalIntegrable 0 t
  have hg' : IntervalIntegrable (fun x => ∑ i ∈ Finset.range 32, g i x) volume 0 t :=
    (continuous_finsetSum _ fun i _ => hg i).intervalIntegrable 0 t
  have h32 : Continuous (mode 32) := by unfold mode; fun_prop
  have h33 : Continuous (mode 33) := by unfold mode; fun_prop
  have hlo : ∫ x in (0 : ℝ)..t, (∑ i ∈ Finset.range 32, f i x) + mode 33 x ≤ S t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hf'.add (h33.intervalIntegrable 0 t))
      (intervalIntegrable_debye_integrand ht) fun x hx => ?_
    have hrem := mul_le_mul_of_nonneg_right (integrand_bounds hx.1).1
      (Real.exp_pos (-(32*x))).le
    have hmode : mode 33 x = Real.exp (-x) * mode 32 x := by
      unfold mode
      rw [← Real.exp_add]
      congr 1
      ring
    change (∑ i ∈ Finset.range 32, f i x) + mode 33 x ≤ x / (Real.exp x - 1)
    rw [div_eq_mul_one_div, geometry 32 hx.1, mul_add, Finset.mul_sum, hmode]
    apply add_le_add_right
    convert hrem using 1 <;> simp [mode]
    ring
  have hhi : T t ≤ ∫ x in (0 : ℝ)..t, (∑ i ∈ Finset.range 32, g i x) + x * mode 32 x := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.le (intervalIntegrable_debyeTwo_integrand ht)
      (hg'.add ((continuous_id.mul h32).intervalIntegrable 0 t)) fun x hx => ?_
    have hrem := mul_le_mul_of_nonneg_right (integrand_bounds hx.1).2
      (mul_nonneg hx.1.le (Real.exp_pos (-(32*x))).le)
    change x^2 / (Real.exp x - 1) ≤ (∑ i ∈ Finset.range 32, g i x) + x * mode 32 x
    rw [div_eq_mul_one_div, geometry 32 hx.1, mul_add, Finset.mul_sum]
    apply add_le_add_right
    convert hrem using 1 <;> simp [mode]
    ring
  rw [intervalIntegral.integral_add hf' (h33.intervalIntegrable 0 t),
    intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable 0 t),
    integrate_mode (by norm_num : (0 : ℝ) < 33)] at hlo
  have hremInt : IntervalIntegrable (fun x => x * mode 32 x) volume 0 t :=
    (continuous_id.mul h32).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hg' hremInt,
    intervalIntegral.integral_finsetSum (fun i _ => (hg i).intervalIntegrable 0 t),
    integrate_x_mode (by norm_num : (0 : ℝ) < 32)] at hhi
  simp only [f, g] at hlo hhi
  have hx (i : ℕ) := integrate_x_mode (t := t) (k := (i : ℝ)+1) (by positivity)
  have hsq (i : ℕ) := integrate_sq_mode (t := t) (k := (i : ℝ)+1) (by positivity)
  simp_rw [hx] at hlo
  simp_rw [hsq] at hhi
  let correction (i : ℕ) : ℝ := mode ((i : ℝ)+1) t *
    (t^2/((i : ℝ)+1) + 3*t/((i : ℝ)+1)^2 + 4/((i : ℝ)+1)^3)
  have hcor0 (i : ℕ) : 0 ≤ correction i := by unfold correction mode; positivity
  have hcor : t * mode 33 t / 33 ≤ ∑ i ∈ Finset.range 32, correction i := by
    have hm : mode 33 t ≤ mode 1 t := by
      unfold mode
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      t * mode 33 t / 33 ≤ t * mode 1 t := by
        have h1 := mul_le_mul_of_nonneg_left hm ht.le
        have h2 : 0 ≤ t * mode 1 t := by unfold mode; positivity
        linarith
      _ ≤ correction 0 := by
        simp [correction]
        have hm1 : 0 ≤ mode 1 t := (Real.exp_pos _).le
        nlinarith [mul_nonneg hm1 (sq_nonneg t), mul_nonneg ht.le hm1]
      _ ≤ _ := Finset.single_le_sum (fun i _ => hcor0 i) (by simp)
  have hrem : 0 ≤ mode 32 t * (t/32 + 1/32^2) := by unfold mode; positivity
  have hsum :
      (∑ i ∈ Finset.range 32, (t * (1 / ((i : ℝ)+1)^2 -
        mode ((i : ℝ)+1) t * (t/((i : ℝ)+1) + 1/((i : ℝ)+1)^2)) -
        2 * (2 / ((i : ℝ)+1)^3 - mode ((i : ℝ)+1) t *
          (t^2/((i : ℝ)+1) + 2*t/((i : ℝ)+1)^2 + 2/((i : ℝ)+1)^3)))) =
      ∑ i ∈ Finset.range 32, (t * (1 / ((i : ℝ)+1)^2) - 4 * (1 / ((i : ℝ)+1)^3) + correction i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold correction
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hlow := mul_le_mul_of_nonneg_left hlo ht.le
  simp only [Finset.sum_sub_distrib] at hlow hhi
  norm_num [mul_add, mul_sub, div_eq_mul_inv] at hlow hhi hsum hcor hrem ⊢
  linarith

/-- The Debye correlation expression is positive when the parameter exceeds twelve. -/
theorem positive_debye {t : ℝ} (ht : 12 < t) :
    0 < 1 - 12 * (t * S t - 2 * T t) / t^3 := by
  have ht0 : 0 < t := by linarith
  have ha : S t ≤ t := by
    calc
      S t ≤ ∫ x in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on_of_le_Ioo ht0.le (intervalIntegrable_debye_integrand ht0)
          intervalIntegrable_const (fun x hx => (integrand_bounds hx.1).2)
      _ = t := by simp
  have hb : 0 ≤ T t :=
    intervalIntegral.integral_nonneg ht0.le (fun x hx => by
      by_cases h : x = 0
      · simp [h]
      · exact div_nonneg (sq_nonneg x) (exp_sub_pos (lt_of_le_of_ne hx.1 (Ne.symm h))).le)
  rw [sub_pos, div_lt_one (pow_pos ht0 _)]
  have hd := mul_le_mul_of_nonneg_left ha ht0.le
  have hc := mul_lt_mul_of_pos_right ht (pow_pos ht0 2)
  nlinarith only [hc, hd, hb]

end D5.S3.Analytic.Probability.FrankCopula
