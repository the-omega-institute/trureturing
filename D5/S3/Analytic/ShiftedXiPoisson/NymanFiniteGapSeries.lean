/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Probability.Moments.Basic]
   utility: none
   digest: Determine exactly when the degree-ordered finite-gap series represents the integral. -/

/-
Copyright 2026 The Omega Institute

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
import D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
import Mathlib.Probability.Moments.Basic

/-! # Growth bounds for the finite-gap series -/

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries

open NymanFiniteGapMovingDepth

private theorem remainder_coeff_ge_pow (rates : List ℝ)
    (hrates : ∀ rate ∈ rates, 0 ≤ rate) {rate : ℝ} (hrate : rate ∈ rates) (j : ℕ) :
    rate ^ j ≤ positiveRemainder rates j 0 := by
  induction rates generalizing j with
  | nil => simp at hrate
  | cons first rest ih =>
    have hfirst := hrates first (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, 0 ≤ r := fun r hr => hrates r (List.mem_cons_of_mem _ hr)
    rcases List.mem_cons.mp hrate with rfl | htail
    · induction j with
      | zero => simp [positiveRemainder, reciprocalProduct]
      | succ j hj =>
        rw [positiveRemainder, pow_succ']
        exact (mul_le_mul_of_nonneg_left hj hfirst).trans
          (le_add_of_nonneg_left (positiveRemainder_nonneg rest hrest 0 le_rfl _))
    · cases j with
      | zero => simp [positiveRemainder, reciprocalProduct]
      | succ j =>
        rw [positiveRemainder]
        exact (ih hrest htail (j + 1)).trans
          (le_add_of_nonneg_right (mul_nonneg hfirst
            (positiveRemainder_nonneg (first :: rest) hrates 0 le_rfl j)))

private theorem remainder_coeff_geometric_upper (rates : List ℝ) {b : ℝ} (hb : 0 < b)
    (hrates : ∀ rate ∈ rates, 0 ≤ rate ∧ rate < b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j : ℕ, positiveRemainder rates j 0 ≤ c * b ^ j := by
  induction rates with
  | nil =>
    refine ⟨1, zero_le_one, fun j => ?_⟩
    cases j with
    | zero => simp [positiveRemainder, reciprocalProduct]
    | succ j => simpa [positiveRemainder] using pow_nonneg hb.le (j + 1)
  | cons rate rest ih =>
    obtain ⟨h0, hrate⟩ := hrates rate (List.mem_cons_self ..)
    obtain ⟨c, hc, htail⟩ := ih (fun r hr => hrates r (List.mem_cons_of_mem _ hr))
    let d := (c + 1) * b / (b - rate)
    have hden : 0 < b - rate := sub_pos.mpr hrate
    have hd : 0 ≤ d := div_nonneg (mul_nonneg (by positivity) hb.le) hden.le
    have hfactor : d * (b - rate) = (c + 1) * b := div_mul_cancel₀ _ hden.ne'
    have hd1 : 1 ≤ d := by
      have hcr : c * b ≥ 0 := mul_nonneg hc hb.le
      have hdr : d * rate ≥ 0 := mul_nonneg hd h0
      exact (le_of_mul_le_mul_right (by nlinarith only [hfactor, hcr, hdr] :
        1 * b ≤ d * b) hb)
    refine ⟨d, hd, fun j => ?_⟩
    induction j with
    | zero => simpa [positiveRemainder, reciprocalProduct] using hd1
    | succ j hj =>
      rw [positiveRemainder]
      calc
        _ ≤ c * b ^ (j + 1) + rate * (d * b ^ j) :=
          add_le_add (htail _) (mul_le_mul_of_nonneg_left hj h0)
        _ = (c * b + rate * d) * b ^ j := by rw [pow_succ]; ring
        _ ≤ (d * b) * b ^ j := by
          have hcb : 0 ≤ b := hb.le
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hfactor, hcb]) (pow_nonneg hb.le _)
        _ = d * b ^ (j + 1) := by rw [pow_succ]; ring

open MeasureTheory Set

/-- Largest inverse scale among the poles present in the depth kernel. -/
noncomputable def inversePoleScale (m : ℕ) (a : ℝ) : ℝ :=
  if m = 0 then 1 else max 1 a⁻¹

private theorem inversePoleScale_pos (m : ℕ) (a : ℝ) : 0 < inversePoleScale m a := by
  by_cases hm : m = 0
  · simp [inversePoleScale, hm]
  · exact zero_lt_one.trans_le (by simp [inversePoleScale, hm])

private theorem inversePoleScale_mem (m : ℕ) (a : ℝ) : inversePoleScale m a ∈ depthRates m a := by
  cases m with
  | zero => simp [inversePoleScale, depthRates]
  | succ m =>
    rcases le_total a⁻¹ (1 : ℝ) with h | h
    · simp [inversePoleScale, depthRates, max_eq_left h]
    · simp [inversePoleScale, depthRates, max_eq_right h]

private theorem rate_le_inversePoleScale (m : ℕ) (a : ℝ) {r : ℝ}
    (hr : r ∈ depthRates m a) : r ≤ inversePoleScale m a := by
  cases m with
  | zero =>
    have h : r = 1 := by simpa [depthRates] using hr
    simp [h, inversePoleScale]
  | succ m =>
    have h : r = 1 ∨ r = a⁻¹ := by simpa [depthRates] using hr
    rcases h with h | h
    · simp [h, inversePoleScale]
    · simp [h, inversePoleScale]

private theorem depth_coeff_ge (m : ℕ) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (a ^ m)⁻¹ * inversePoleScale m a ^ j ≤ depthRemainder m j a 0 :=
  mul_le_mul_of_nonneg_left
    (remainder_coeff_ge_pow (depthRates m a) (depthRates_nonneg m ha)
      (inversePoleScale_mem m a) j) (by positivity)

private theorem depth_coeff_upper (m : ℕ) {a b : ℝ} (ha : 0 < a)
    (hb : inversePoleScale m a < b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j : ℕ, depthRemainder m j a 0 ≤ c * b ^ j := by
  obtain ⟨c, hc, hcoeff⟩ := remainder_coeff_geometric_upper (depthRates m a)
    ((inversePoleScale_pos m a).trans hb)
    (fun r hr => ⟨depthRates_nonneg m ha r hr, (rate_le_inversePoleScale m a hr).trans_lt hb⟩)
  refine ⟨(a ^ m)⁻¹ * c, by positivity, fun j => ?_⟩
  rw [depthRemainder, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcoeff j) (by positivity)

private theorem depth_mass_upper (m j : ℕ) {a : ℝ} (ha : 0 < a) :
    0 ≤ depthRemainderMass m (j + 1) a ∧ depthRemainderMass m (j + 1) a ≤
      2 * (depthRemainder m (j + 1) a 0 + depthRemainder m j a 0) := by
  let c := depthRemainder m (j + 1) a 0 + depthRemainder m j a 0
  let f := fun u : ℝ => depthRemainder m (j + 1) a (u ^ 2)
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f u ∧ f u ≤ c * (1 + u ^ 2)⁻¹ := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    simpa only [f, c, div_eq_mul_inv] using
      (depthRemainder_bound m j ha (sq_pos_of_pos (mem_Ioi.mp hu)))
  have hc : IntegrableOn (fun u : ℝ => c * (1 + u ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul c).integrableOn
  have h := integral_mono_ae (integrable_depthRemainder m j ha) hc (hbound.mono fun _ h => h.2)
  have hm : (∫ u in Ioi (0 : ℝ), c * (1 + u ^ 2)⁻¹) = c * (Real.pi / 2) := by
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rw [hm] at h
  unfold depthRemainderMass
  refine ⟨mul_nonneg (by positivity) (integral_nonneg_of_ae (hbound.mono fun _ h => h.1)), ?_⟩
  calc
    4 / Real.pi * (∫ u in Ioi (0 : ℝ), f u) ≤ 4 / Real.pi * (c * (Real.pi / 2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * c := by field_simp [Real.pi_ne_zero]; ring

open ProbabilityTheory NymanHigherGapCorrections
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (normalizedGamma_integral)

private theorem expMeasure_tilt_integrable {t : ℝ} (ht : t < 1) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure 1) := by
  apply Integrable.of_integral_ne_zero
  rw [show expMeasure 1 = gammaMeasure ((0 : ℕ) + 1) 1 by simp [expMeasure],
    normalizedGamma_integral]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
  have hl : (fun x : ℝ => Real.exp (-x) * Real.exp (t * x)) =
      fun x => Real.exp ((t - 1) * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hl, integral_exp_mul_Ioi (sub_neg.mpr ht), mul_zero, Real.exp_zero]
  exact div_ne_zero (by norm_num) (sub_ne_zero.mpr ht.ne)

private theorem gap_exp_integrable (n : ℕ) (p : Fin (n + 1) → ℝ) {t : ℝ}
    (ht : ∀ i, t * (p i) ^ 2 < 1) :
    Integrable (fun x => Real.exp (t * gapVariable p x)) (gapLaw n) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let X (i : Fin (n + 1)) (r : ℝ) := (p i) ^ 2 * r
  let μ : Fin (n + 1) → Measure ℝ := fun _ => expMeasure 1
  have hm (i : Fin (n + 1)) : Measurable (X i) := measurable_const.mul measurable_id
  have hi : iIndepFun (fun i x => X i (x i)) (Measure.pi μ) :=
    iIndepFun_pi (fun i => (hm i).aemeasurable)
  have htilt (i : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → ℝ =>
      Real.exp (t * X i (x i))) (Measure.pi μ) := by
    have h := (measurePreserving_eval μ i).integrable_comp_of_integrable
      (expMeasure_tilt_integrable (ht i))
    simpa only [Function.comp_def, Function.eval, X, ← mul_assoc] using h
  simpa only [gapVariable, gapLaw, μ, X, Finset.sum_apply] using
    hi.integrable_exp_mul_sum (t := t) (fun i => (hm i).comp (measurable_pi_apply i))
      (s := Finset.univ) (fun i _ => htilt i)

private theorem gap_moment_geometric (n : ℕ) (p : Fin (n + 1) → ℝ) {t : ℝ}
    (ht : 0 < t) (hpg : ∀ i, t * (p i) ^ 2 < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, 0 ≤ gapMoment k n p ∧ gapMoment k n p ≤ c * t⁻¹ ^ k := by
  let f := fun x => Real.exp (t * gapVariable p x)
  let μ := gapLaw n
  have hf : Integrable f μ := gap_exp_integrable n p hpg
  have hY : ∀ᵐ x ∂μ, 0 ≤ gapVariable p x := by
    unfold μ gapLaw
    filter_upwards [NymanSimplexGapMass.weighted_exp_ae_pos n] with x hx
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i).le
  refine ⟨∫ x, f x ∂μ, integral_nonneg fun x => (Real.exp_pos _).le, fun k => ?_⟩
  let moment := fun x => gapVariable p x ^ k / (k.factorial : ℝ)
  have hb : ∀ᵐ x ∂μ, 0 ≤ moment x ∧ moment x ≤ f x * t⁻¹ ^ k := by
    filter_upwards [hY] with x hx
    refine ⟨by dsimp [moment]; positivity, ?_⟩
    have htPow : 0 < t ^ k := pow_pos ht _
    have hpow := Real.pow_div_factorial_le_exp (t * gapVariable p x) (mul_nonneg ht.le hx) k
    rw [mul_pow] at hpow
    dsimp [moment, f]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ htPow]
    convert hpow using 1
    ring
  change 0 ≤ (∫ x, moment x ∂μ) ∧ (∫ x, moment x ∂μ) ≤ _
  have hdom := hf.mul_const (t⁻¹ ^ k)
  have hm : Integrable moment μ := by
    have measurableMoment : Measurable moment := by unfold moment gapVariable; fun_prop
    refine hdom.mono' measurableMoment.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    simpa [Real.norm_of_nonneg hx.1] using hx.2
  rw [← integral_mul_const]
  exact ⟨integral_nonneg_of_ae (hb.mono fun _ hx => hx.1),
    integral_mono_ae hm hdom (hb.mono fun _ hx => hx.2)⟩

private theorem half_mass_upper (k n : ℕ) (p : Fin (n + 1) → ℝ) :
    0 ≤ gapHalfIntegerMass k n p ∧ gapHalfIntegerMass k n p ≤
      2 * (gapMoment k n p + gapMoment (k + 1) n p) := by
  let c := gapMoment k n p + gapMoment (k + 1) n p
  let f := fun u => gapMoment k n p - gapRemainder k n p u
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f u ∧ f u ≤ c * (1 + u ^ 2)⁻¹ := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    obtain ⟨h0, h1⟩ := gapRemainder_bounds k n p hu0
    have h2 := (gapRemainder_bounds (k + 1) n p hu0).2
    have h3 := gapRemainder_adjacent k n p hu0
    refine ⟨sub_nonneg.mpr h1, ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp [f, c]
    nlinarith only [h0, h2, h3]
  have hc : IntegrableOn (fun u : ℝ => c * (1 + u ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul c).integrableOn
  have hl := integral_mono_ae (gapDefect_integrable k n p) hc (hbound.mono fun _ h => h.2)
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at hl
  unfold gapHalfIntegerMass
  refine ⟨mul_nonneg (by positivity) (integral_nonneg_of_ae (hbound.mono fun _ h => h.1)), ?_⟩
  calc
    4 / Real.pi * (∫ u in Ioi (0 : ℝ), f u) ≤ 4 / Real.pi * (c * (Real.pi / 2)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2 * c := by field_simp [Real.pi_ne_zero]; ring

private theorem half_mass_single_lower (k n : ℕ) (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    2 * ((p i) ^ 2) ^ ((k : ℝ) + 1 / 2) ≤ gapHalfIntegerMass k n p := by
  let r : ℝ := (k : ℝ) + 1 / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hp : MeasurePreserving (fun x : Fin (n + 1) → ℝ => x i) (gapLaw n) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin (n + 1) => expMeasure 1) i
  have hcoord : Integrable (fun x => (x i) ^ r) (gapLaw n) :=
    hp.integrable_comp_of_integrable (unit_exponential_rpow_integrable hr)
  have hmajor : Integrable (fun x => gapVariable p x ^ r) (gapLaw n) :=
    weighted_exponential_rpow_integrable n (fun j => (p j) ^ 2) (fun _ => sq_nonneg _) hr
  have hpos : ∀ᵐ x ∂gapLaw n, ∀ j, 0 < x j := NymanSimplexGapMass.weighted_exp_ae_pos n
  have hpoint : ∀ᵐ x ∂gapLaw n, ((p i) ^ 2) ^ r * (x i) ^ r ≤ gapVariable p x ^ r := by
    filter_upwards [hpos] with x hx
    rw [← Real.mul_rpow (sq_nonneg (p i)) (hx i).le]
    exact Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (hx i).le)
      (Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (hx j).le) (Finset.mem_univ i)) hr
  have hMono := integral_mono_ae (hcoord.const_mul (((p i) ^ 2) ^ r)) hmajor hpoint
  rw [integral_const_mul] at hMono
  have hm := integral_map (μ := gapLaw n) hp.measurable.aemeasurable
    (f := fun x : ℝ => x ^ r)
    ((Real.continuous_rpow_const hr).aestronglyMeasurable)
  rw [hp.map_eq] at hm
  have hExp : (∫ x : ℝ, x ^ r ∂expMeasure 1) = Real.Gamma (r + 1) := by
    rw [show expMeasure 1 = gammaMeasure ((0 : ℕ) + 1) 1 by simp [expMeasure],
      normalizedGamma_integral]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
    rw [Real.Gamma_eq_integral (by positivity)]
    simp only [add_sub_cancel_right, mul_comm]
  rw [← hm, hExp] at hMono
  have hd : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [gapHalfIntegerMass_eq_moment]
  have hh : (k : ℝ) + 3 / 2 = r + 1 := by dsimp [r]; ring
  rw [hh]
  change 2 * ((p i) ^ 2) ^ r ≤ (2 / Real.Gamma (r + 1)) * ∫ x, gapVariable p x ^ r ∂gapLaw n
  calc
    _ = (2 / Real.Gamma (r + 1)) * (((p i) ^ 2) ^ r * Real.Gamma (r + 1)) := by
      field_simp [hd.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hMono (by positivity)

open Filter
open scoped Topology

/-- Largest squared coordinate of a nonempty gap vector. -/
noncomputable def largestGapSquare {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (p i) ^ 2

private theorem gap_square_le_largest {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (p i) ^ 2 ≤ largestGapSquare p :=
  Finset.le_sup' (s := Finset.univ) (fun j => (p j) ^ 2) (Finset.mem_univ i)

private theorem largestGapSquare_nonneg {n : ℕ} (p : Fin (n + 1) → ℝ) :
    0 ≤ largestGapSquare p := (sq_nonneg (p 0)).trans (gap_square_le_largest p 0)

private theorem exists_slack_scales {b v : ℝ} (hv : 0 ≤ v)
    (h : b * v < 1) : ∃ d t : ℝ, b < d ∧ d < t ∧ t * v < 1 := by
  by_cases hzero : v = 0
  · exact ⟨b + 1, b + 2, by linarith, by linarith, by simp [hzero]⟩
  have hv0 := lt_of_le_of_ne hv (Ne.symm hzero)
  have hlt : b < 1 / v := (lt_div_iff₀ hv0).mpr h
  obtain ⟨t, hbt, ht⟩ := exists_between hlt
  obtain ⟨d, hbd, hdt⟩ := exists_between hbt
  exact ⟨d, t, hbd, hdt, (lt_div_iff₀ hv0).mp ht⟩

private noncomputable def evenCoefficient (m n : ℕ) (a : ℝ)
    (p : Fin (n + 1) → ℝ) (k : ℕ) :=
  gapMoment k n p * depthRemainderMass m (n + k + 1) a

private noncomputable def oddMagnitude (m n : ℕ) (a : ℝ)
    (p : Fin (n + 1) → ℝ) (k : ℕ) :=
  depthRemainder m (n + k + 1) a 0 * gapHalfIntegerMass k n p

private theorem coefficients_geometric (m n : ℕ) {a : ℝ} (ha : 0 < a) (p : Fin (n + 1) → ℝ)
    (h : inversePoleScale m a * largestGapSquare p < 1) :
    ∃ c ρ : ℝ, 0 ≤ c ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
      0 ≤ evenCoefficient m n a p k ∧ evenCoefficient m n a p k ≤ c * ρ ^ k ∧
      0 ≤ oddMagnitude m n a p k ∧ oddMagnitude m n a p k ≤ c * ρ ^ k := by
  obtain ⟨d, t, hd, hdt, ht⟩ := exists_slack_scales (largestGapSquare_nonneg p) h
  have hd0 : 0 < d := (inversePoleScale_pos m a).trans hd
  have ht0 : 0 < t := hd0.trans hdt
  have hti : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  obtain ⟨cD, hcD, hD⟩ := depth_coeff_upper m ha hd
  obtain ⟨cG, hcG, hG⟩ := gap_moment_geometric n p ht0 fun i =>
    (mul_le_mul_of_nonneg_left (gap_square_le_largest p i) ht0.le).trans_lt ht
  let e := 2 * cD * (d ^ (n + 1) + d ^ n)
  let o := 2 * cG * (1 + t⁻¹)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have ho : 0 ≤ o := by dsimp [o]; positivity
  let c := max (cG * e) (cD * d ^ (n + 1) * o)
  have hc : 0 ≤ c := (mul_nonneg hcG he).trans (le_max_left _ _)
  refine ⟨c, d * t⁻¹, hc, mul_nonneg hd0.le hti, ?_, fun k => ?_⟩
  · rw [← div_eq_mul_inv, div_lt_one ht0]
    exact hdt
  have hM := depth_mass_upper m (n + k) ha
  have hJ : depthRemainderMass m (n + k + 1) a ≤ e * d ^ k := by
    refine hM.2.trans ?_
    calc
      2 * (depthRemainder m (n + k + 1) a 0 + depthRemainder m (n + k) a 0) ≤
          2 * (cD * d ^ (n + k + 1) + cD * d ^ (n + k)) := by
        gcongr
        · exact hD _
        · exact hD _
      _ = e * d ^ k := by
        rw [show n + k + 1 = (n + 1) + k by omega, pow_add, pow_add]
        dsimp [e]
        ring
  have hK := half_mass_upper k n p
  have hK' : gapHalfIntegerMass k n p ≤ o * t⁻¹ ^ k := by
    refine hK.2.trans ?_
    calc
      _ ≤ 2 * (cG * t⁻¹ ^ k + cG * t⁻¹ ^ (k + 1)) := by
        gcongr
        · exact (hG k).2
        · exact (hG (k + 1)).2
      _ = o * t⁻¹ ^ k := by rw [pow_succ]; dsimp [o]; ring
  have hC0 : 0 ≤ depthRemainder m (n + k + 1) a 0 := by
    unfold depthRemainder
    exact mul_nonneg (by positivity)
      (positiveRemainder_nonneg _ (depthRates_nonneg m ha) 0 le_rfl _)
  refine ⟨mul_nonneg (hG k).1 hM.1, ?_, mul_nonneg hC0 hK.1, ?_⟩
  · unfold evenCoefficient
    calc
      _ ≤ (cG * t⁻¹ ^ k) * (e * d ^ k) := mul_le_mul (hG k).2 hJ hM.1 (by positivity)
      _ = (cG * e) * (d * t⁻¹) ^ k := by rw [mul_pow]; ring
      _ ≤ c * (d * t⁻¹) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · unfold oddMagnitude
    calc
      _ ≤ (cD * d ^ (n + k + 1)) * (o * t⁻¹ ^ k) :=
        mul_le_mul (hD _) hK' hK.1 (by positivity)
      _ = (cD * d ^ (n + 1) * o) * (d * t⁻¹) ^ k := by
        rw [show n + k + 1 = n + 1 + k by omega, pow_add, mul_pow]
        ring
      _ ≤ c * (d * t⁻¹) ^ k := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem odd_magnitudes_bounded_away (m n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) (h : 1 ≤ inversePoleScale m a * largestGapSquare p) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ oddMagnitude m n a p k := by
  let b := inversePoleScale m a
  let v := largestGapSquare p
  have hb := inversePoleScale_pos m a
  have hv0 := largestGapSquare_nonneg p
  have hv : 0 < v := by
    by_contra! hh
    have hz : v = 0 := le_antisymm hh hv0
    change 1 ≤ b * v at h
    rw [hz, mul_zero] at h
    norm_num at h
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
    (fun i => (p i) ^ 2)
  change v = (p i) ^ 2 at hi
  let c := (a ^ m)⁻¹ * b ^ (n + 1) * (2 * v ^ (1 / 2 : ℝ))
  refine ⟨c, by dsimp [c]; positivity, fun k => ?_⟩
  have hk := half_mass_single_lower k n p i
  rw [← hi, Real.rpow_add hv, Real.rpow_natCast] at hk
  have hC := depth_coeff_ge m ha (n + k + 1)
  change (a ^ m)⁻¹ * b ^ (n + k + 1) ≤ _ at hC
  have hpow : 1 ≤ (b * v) ^ k := one_le_pow₀ h
  unfold oddMagnitude
  calc
    c = c * 1 := (mul_one _).symm
    _ ≤ c * (b * v) ^ k := mul_le_mul_of_nonneg_left hpow (by dsimp [c]; positivity)
    _ = ((a ^ m)⁻¹ * b ^ (n + k + 1)) * (2 * (v ^ k * v ^ (1 / 2 : ℝ))) := by
      rw [show n + k + 1 = n + 1 + k by omega, pow_add, mul_pow]
      dsimp [c]
      ring
    _ ≤ _ := mul_le_mul hC hk (by positivity) (le_trans (by positivity) hC)

/-- Signed coefficient sequence with even and odd powers listed in degree order. -/
noncomputable def finiteGapSeriesTerm (m n : ℕ) (a : ℝ) (p : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  Sum.elim (evenCoefficient m n a p) (fun k => -oddMagnitude m n a p k) ∘
    Equiv.natSumNatEquivNat.symm

private theorem finiteGapSeriesTerm_odd (m n : ℕ) (a : ℝ) (p : Fin (n + 1) → ℝ) (k : ℕ) :
    finiteGapSeriesTerm m n a p (2 * k + 1) = -oddMagnitude m n a p k := by
  have h : Equiv.natSumNatEquivNat (Sum.inr k) = 2 * k + 1 := by simp
  rw [← h]
  simp [finiteGapSeriesTerm]

private theorem recurrence_pair (m n : ℕ) {a : ℝ} (ha : 0 < a) (p : Fin (n + 1) → ℝ) (k : ℕ) :
    higherRemainderMass m k n a p =
      evenCoefficient m n a p k - oddMagnitude m n a p k + higherRemainderMass m (k + 1) n a p := by
  have h := ((higher_gap_recurrence m n ha p).2 k).1
  rwa [← gapHalfIntegerMass_eq_moment] at h

/-- The pole and gap scales determine convergence. Inside the boundary the series sums to the
weighted integral and the positive remainder has a geometric majorant. -/
theorem finite_gap_series_convergence (m n : ℕ) {a : ℝ} (ha : 0 < a) (p : Fin (n + 1) → ℝ) :
    let b := inversePoleScale m a
    let v := largestGapSquare p
    let T := finiteGapSeriesTerm m n a p
    (Summable T ↔ b * v < 1) ∧
      (b * v < 1 → HasSum T (depthWeightedMass m (n + 1) a p) ∧
        ∃ c ρ : ℝ, 0 ≤ c ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
          0 ≤ higherRemainderMass m (k + 1) n a p ∧
            higherRemainderMass m (k + 1) n a p ≤ c * ρ ^ (k + 1)) ∧
      (1 ≤ b * v → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, T (2 * k + 1) ≤ -c) := by
  dsimp only
  let A := fun k => higherRemainderMass m k n a p
  have himp (h : inversePoleScale m a * largestGapSquare p < 1) :
      HasSum (finiteGapSeriesTerm m n a p) (depthWeightedMass m (n + 1) a p) ∧
      ∃ c ρ : ℝ, 0 ≤ c ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
        0 ≤ A (k + 1) ∧ A (k + 1) ≤ c * ρ ^ (k + 1) := by
    obtain ⟨c, ρ, hc, hρ, hρ1, hcoeff⟩ := coefficients_geometric m n ha p h
    let E := evenCoefficient m n a p
    let O := oddMagnitude m n a p
    have hgeom : Summable (fun k => c * ρ ^ k) :=
      (summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hρ] using hρ1)).mul_left c
    have hE : Summable E := hgeom.of_norm_bounded fun k => by
      simpa [Real.norm_of_nonneg (hcoeff k).1, E] using (hcoeff k).2.1
    have hO : Summable O := hgeom.of_norm_bounded fun k => by
      simpa [Real.norm_of_nonneg (hcoeff k).2.2.1, O] using (hcoeff k).2.2.2
    have hA (k : ℕ) : 0 ≤ A (k + 1) ∧ A (k + 1) ≤ c * ρ ^ (k + 1) := by
      obtain ⟨_, hlo, hhi⟩ := (higher_gap_recurrence m n ha p).2 k
      exact ⟨hlo, hhi.trans (hcoeff (k + 1)).2.1⟩
    have hA0 : Tendsto A atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      have hbound : Tendsto (fun k : ℕ => c * ρ ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr (by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul c)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun k => (hA k).1) (fun k => (hA k).2)
    have htel (N : ℕ) : ∑ k ∈ Finset.range N, (E k - O k) = A 0 - A N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hN : A N = E N - O N + A (N + 1) := recurrence_pair m n ha p N
        linarith only [hN]
    have hl : Tendsto (fun N => ∑ k ∈ Finset.range N, (E k - O k)) atTop (𝓝 (A 0)) := by
      simp_rw [htel]
      simpa using tendsto_const_nhds.sub hA0
    have hpair := hE.hasSum.sub hO.hasSum
    have hvalue : (∑' n, E n) - (∑' n, O n) = A 0 :=
      tendsto_nhds_unique hpair.tendsto_sum_nat hl
    have hsplit : HasSum (Sum.elim E (fun k => -O k)) ((∑' n, E n) - (∑' n, O n)) := by
      simpa only [sub_eq_add_neg] using
        (HasSum.sum (f := Sum.elim E (fun k => -O k)) hE.hasSum hO.hasSum.neg)
    have h0 := (higher_gap_recurrence m n ha p).1
    rw [hvalue, show A 0 = depthWeightedMass m (n + 1) a p from h0] at hsplit
    exact ⟨Equiv.natSumNatEquivNat.symm.hasSum_iff.mpr hsplit, c, ρ, hc, hρ, hρ1, hA⟩
  have oddBound (h : 1 ≤ inversePoleScale m a * largestGapSquare p) :
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, finiteGapSeriesTerm m n a p (2 * k + 1) ≤ -c := by
    obtain ⟨c, hc, hb⟩ := odd_magnitudes_bounded_away m n ha p h
    refine ⟨c, hc, fun k => ?_⟩
    rw [finiteGapSeriesTerm_odd]
    exact neg_le_neg (hb k)
  refine ⟨⟨?_, fun h => (himp h).1.summable⟩, himp, oddBound⟩
  intro hT
  by_contra! h
  obtain ⟨c, hc, hle⟩ := oddBound h
  have hseq : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      change k ≤ 2 * k + 1
      omega) tendsto_id
  have hlim := hT.tendsto_atTop_zero.comp hseq
  have hn : (0 : ℝ) ≤ -c := le_of_tendsto hlim (Eventually.of_forall hle)
  linarith

end D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries
