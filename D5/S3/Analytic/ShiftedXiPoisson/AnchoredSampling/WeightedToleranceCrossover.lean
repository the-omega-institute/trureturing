/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: The share comparison has an exact scale of reversal and a uniform limiting law. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover

private noncomputable def profile (t p x : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - t * x)) / 2 - p * t * x / 4

private noncomputable def profileDeriv (t p x : ℝ) : ℝ :=
  -t / (4 * Real.sqrt (1 - t * x)) - p * t / 4

private noncomputable def reciprocal (x : ℝ) : ℝ := 1 / x ^ 2 + 1 / x + 1 / (1 - x)
private noncomputable def reciprocalDeriv (x : ℝ) : ℝ :=
  -2 / x ^ 3 - 1 / x ^ 2 + 1 / (1 - x) ^ 2

private theorem profile_deriv {t p x : ℝ} (hx : 0 < 1 - t * x) :
    HasDerivAt (profile t p) (profileDeriv t p x) x := by
  have hz := hasDerivAt_id x
  have hs := (Real.hasDerivAt_sqrt hx.ne').comp x ((hz.const_mul t).const_sub 1)
  have hl := (hz.const_mul (p * t)).div_const 4
  have h := ((hs.const_add 1).div_const 2).sub hl
  convert h using 1
  · rfl
  · unfold profileDeriv
    have hs0 := (Real.sqrt_pos.2 hx).ne'
    field_simp [hs0]
    ring

private theorem profile_deriv_deriv {t p x : ℝ} (hx : 0 < 1 - t * x) :
    HasDerivAt (profileDeriv t p) (-(t ^ 2) / (8 * Real.sqrt (1 - t * x) ^ 3)) x := by
  have hz := hasDerivAt_id x
  have hs := (Real.hasDerivAt_sqrt hx.ne').comp x ((hz.const_mul t).const_sub 1)
  have hs0 := (Real.sqrt_pos.2 hx).ne'
  have h := ((hasDerivAt_const x (-t)).div (hs.const_mul 4)
    (mul_ne_zero (by norm_num) hs0)).sub_const (p * t / 4)
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, id_eq]
    field_simp [hs0]
    ring

private theorem reciprocal_deriv {x : ℝ} (hx : 0 < x) (hg : 0 < 1 - x) :
    HasDerivAt reciprocal (reciprocalDeriv x) x := by
  have hz := hasDerivAt_id x
  have h₁ := ((hz.pow 2).inv (pow_ne_zero _ hx.ne'))
  have h₂ := hz.inv hx.ne'
  have h₃ := (hz.const_sub 1).inv hg.ne'
  convert (h₁.add h₂).add h₃ using 1
  · funext v
    simp [reciprocal, one_div]
  · unfold reciprocalDeriv
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hx.ne', hg.ne']
    ring

private theorem reciprocal_deriv_deriv {x : ℝ} (hx : 0 < x) (hg : 0 < 1 - x) :
    HasDerivAt reciprocalDeriv (6 / x ^ 4 + 2 / x ^ 3 + 2 / (1 - x) ^ 3) x := by
  have hz := hasDerivAt_id x
  have h₁ := ((hz.pow 3).inv (pow_ne_zero _ hx.ne')).const_mul (-2)
  have h₂ := ((hz.pow 2).inv (pow_ne_zero _ hx.ne'))
  have h₃ := (((hz.const_sub 1).pow 2).inv (pow_ne_zero _ hg.ne'))
  convert (h₁.sub h₂).add h₃ using 1
  · funext v
    simp [reciprocalDeriv, div_eq_mul_inv]
  · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hx.ne', hg.ne']
    ring

private theorem product_second_positive {t p x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ slope > 0, HasDerivAt
      (fun a => profileDeriv t p a * reciprocal a + profile t p a * reciprocalDeriv a)
      slope x := by
  have hx0 := hx.1
  have hx1 := hx.2
  have ht0 := ht.1
  have ht1 := ht.2
  have hp0 := hp.1
  have hp1 := hp.2
  have hg : 0 < 1 - x := by linarith
  have htx : t * x ≤ 1 / 4 := (mul_le_of_le_one_left hx0.le ht1).trans hx1
  have hrad : 0 < 1 - t * x := by linarith
  let s := Real.sqrt (1 - t * x)
  have hs : 3 / 4 ≤ s := (Real.le_sqrt (by norm_num) hrad.le).2 (by linarith)
  have hs0 : 0 < s := by linarith
  have hF : 3 / 4 ≤ profile t p x := by
    have hptx := mul_le_of_le_one_left (mul_nonneg ht0 hx0.le) hp1
    unfold profile
    change 3 / 4 ≤ (1 + s) / 2 - p * t * x / 4
    nlinarith only [hs, hptx, htx]
  have hF' : profileDeriv t p x ≤ 0 := by
    unfold profileDeriv
    change -t / (4 * s) - p * t / 4 ≤ 0
    have ha : -t / (4 * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ p * t / 4 := by positivity
    linarith
  have hF'' : -1 ≤ -(t ^ 2) / (8 * s ^ 3) := by
    have hs3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3 / 4 by norm_num) hs 3
    have ht2 := pow_le_pow_left₀ ht0 ht1 2
    apply (le_div_iff₀ (by positivity : 0 < 8 * s ^ 3)).2
    nlinarith only [hs3, ht2]
  have hr0 : 0 < reciprocal x := by unfold reciprocal; positivity
  have hr' : reciprocalDeriv x ≤ 0 := by
    have hsq := pow_le_pow_left₀ hx0.le (show x ≤ 1 - x by linarith) 2
    have hinv : 1 / (1 - x) ^ 2 ≤ 1 / x ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
    have hn : 0 ≤ 2 / x ^ 3 := by positivity
    unfold reciprocalDeriv
    rw [neg_div]
    linarith only [hinv, hn]
  have hr'' : 3 * reciprocal x ≤ 6 / x ^ 4 + 2 / x ^ 3 + 2 / (1 - x) ^ 3 := by
    have hx2 := pow_le_pow_left₀ hx0.le hx1 2
    have hrational : 1 / (1 - x) ≤ 1 / x ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hx2, hx1])
    have hsmall : 1 / x ≤ 1 / x ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [mul_nonneg hx0.le (show 0 ≤ 1 - x by linarith)]
    have hlarge : 9 / x ^ 2 ≤ 6 / x ^ 4 := by
      apply (le_div_iff₀ (by positivity : 0 < x ^ 4)).2
      field_simp [hx0.ne']
      nlinarith only [hx2, mul_nonneg (sq_nonneg x) (show 0 ≤ 6 - 9 * x ^ 2 by nlinarith only [hx2])]
    have h₂ : 0 ≤ 2 / x ^ 3 := by positivity
    have h₃ : 0 ≤ 2 / (1 - x) ^ 3 := by positivity
    unfold reciprocal
    simp only [div_eq_mul_inv, one_mul] at hrational hsmall hlarge h₂ h₃ ⊢
    linarith only [hrational, hsmall, hlarge, h₂, h₃]
  let d2 := 6 / x ^ 4 + 2 / x ^ 3 + 2 / (1 - x) ^ 3
  let s2 := -(t ^ 2) / (8 * s ^ 3)
  let slope := s2 * reciprocal x + 2 * (profileDeriv t p x * reciprocalDeriv x) + profile t p x * d2
  have hmix := mul_nonneg_of_nonpos_of_nonpos hF' hr'
  have hlower := mul_le_mul_of_nonneg_right hF'' hr0.le
  have hupper := mul_le_mul hF hr'' (by positivity : 0 ≤ 3 * reciprocal x) (by linarith)
  refine ⟨slope, ?_, ?_⟩
  · dsimp only [slope, s2, d2]
    nlinarith only [hr0, hmix, hlower, hupper]
  · have h₁ := (profile_deriv_deriv (t := t) (p := p) hrad).mul (reciprocal_deriv hx0 hg)
    have h₂ := (profile_deriv (t := t) (p := p) hrad).mul (reciprocal_deriv_deriv hx0 hg)
    convert h₁.add h₂ using 1
    dsimp [slope, s2, s, d2]
    ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weightedCost weightedCost_eq_scalar)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
  (weighted_tolerance_expansion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open scoped Matrix.Norms.Operator

private noncomputable def endpoint (γ q t p x : ℝ) : ℝ :=
  weightedCost (q * p) (q * (1 - p)) γ t x 1

private noncomputable def outer (t : ℝ) : ℝ := (1 + Real.sqrt (1 - t)) / 2
private noncomputable def anchor (t : ℝ) : ℝ := outer t - t / 4

private theorem slice_eq {γ q t p x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hγ : 0 ≤ γ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    endpoint γ q t p x =
      8 * (γ * outer t - q * p * anchor t) +
      (8 - 2 * t) * (γ * outer t - q * p * anchor t) * (x / (1 - x)) +
      q * (8 - 2 * t) * (profile t p x * reciprocal x) := by
  unfold endpoint
  rw [weightedCost_eq_scalar (mul_nonneg hq hp.1) (mul_nonneg hq (sub_nonneg.mpr hp.2))
    hγ ht hx.1 hx.2 le_rfl]
  change ((8 - 2 * (t * 1)) *
    ((q * p + q * (1 - p)) * triplePositiveFactor t x - q * p * t / (4 * x)) +
    (8 - 2 * (t * x)) * ((γ - q * p) * triplePositiveFactor t 1 + q * p * t / (4 * 1))) /
    (1 - x) = _
  unfold triplePositiveFactor profile reciprocal anchor outer
  norm_num
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private noncomputable def endpointDeriv (γ q t p x : ℝ) : ℝ :=
  (8 - 2 * t) * (γ * outer t - q * p * anchor t) / (1 - x) ^ 2 +
  q * (8 - 2 * t) * (profileDeriv t p x * reciprocal x + profile t p x * reciprocalDeriv x)

private theorem endpoint_deriv {γ q t p x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hγ : 0 ≤ γ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (endpoint γ q t p) (endpointDeriv γ q t p x) x := by
  have hg := sub_pos.mpr hx.2
  have htx : 0 < 1 - t * x := sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht.2).trans_lt hx.2)
  have hz := hasDerivAt_id x
  have hquot := hz.div (hz.const_sub 1) hg.ne'
  have hinner := ((profile_deriv (p := p) htx).mul (reciprocal_deriv hx.1 hg)).const_mul
    (q * (8 - 2 * t))
  let k := (8 - 2 * t) * (γ * outer t - q * p * anchor t)
  let c := 8 * (γ * outer t - q * p * anchor t)
  have h := ((hquot.const_mul k).const_add c).add hinner
  have hdiff : HasDerivAt (fun a => c + k * (a / (1 - a)) +
      q * (8 - 2 * t) * (profile t p a * reciprocal a)) (endpointDeriv γ q t p x) x := by
    convert h using 1
    · rfl
    · unfold endpointDeriv
      dsimp only [k, id_eq]
      ring
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with a ha
  exact slice_eq ht hp hq hγ ha

private theorem endpoint_strictMono_deriv {γ q t p : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 < q) (hγq : q < γ) :
    StrictMonoOn (endpointDeriv γ q t p) (Ioc 0 (1 / 4)) := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hA : 0 < 8 - 2 * t := by linarith
  have ho : 0 < outer t := by unfold outer; positivity
  have ha : 0 ≤ anchor t := by
    unfold anchor outer
    linarith [Real.sqrt_nonneg (1 - t)]
  have haq : q * p * anchor t ≤ q * outer t := by
    have hap : p * anchor t ≤ outer t := by
      have hpa := mul_le_of_le_one_left ha hp.2
      exact hpa.trans (sub_le_self _ (div_nonneg ht0.le (by norm_num)))
    calc
      q * p * anchor t = q * (p * anchor t) := by ring
      _ ≤ q * outer t := mul_le_mul_of_nonneg_left hap hq.le
  have hk : 0 < (8 - 2 * t) * (γ * outer t - q * p * anchor t) := by
    have := mul_lt_mul_of_pos_right hγq ho
    exact mul_pos hA (sub_pos.mpr (haq.trans_lt this))
  have hnormal (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) :
      ∃ d > 0, HasDerivAt (endpointDeriv γ q t p) d x := by
    have hx1 := hx.2
    have hg : 0 < 1 - x := by linarith
    let k := (8 - 2 * t) * (γ * outer t - q * p * anchor t)
    obtain ⟨d, hd0, hd⟩ := product_second_positive ⟨ht0.le, ht1⟩ hp hx
    have hz := hasDerivAt_id x
    have hregular := (hasDerivAt_const x k).div
      ((hz.const_sub 1).pow 2) (pow_ne_zero _ hg.ne')
    have hr : HasDerivAt (fun a => k / (1 - a) ^ 2) (2 * k / (1 - x) ^ 3) x := by
      convert hregular using 1
      · rfl
      · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
        field_simp [hg.ne']
        ring
    refine ⟨2 * k / (1 - x) ^ 3 + q * (8 - 2 * t) * d, ?_, ?_⟩
    · change 0 < k at hk
      positivity
    · exact hr.add (hd.const_mul (q * (8 - 2 * t)))
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    obtain ⟨_, _, h⟩ := hnormal x hx
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hp, h⟩ := hnormal x (interior_subset hx)
    rwa [h.deriv]

private noncomputable def discount (t x : ℝ) : ℝ :=
  (8 - 2 * t) * (t / (4 * x) + outer t / (1 - x)) + 2 * t * anchor t

private noncomputable def discountDeriv (t x : ℝ) : ℝ :=
  (8 - 2 * t) * (outer t / (1 - x) ^ 2 - t / (4 * x ^ 2))

private theorem discount_pos {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < discount t x := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hx0 := hx.1
  have hg := sub_pos.mpr hx.2
  have hA : 0 < 8 - 2 * t := by linarith
  have ho : 0 < outer t := by unfold outer; positivity
  have ha : 0 ≤ anchor t := by
    unfold anchor outer
    linarith [Real.sqrt_nonneg (1 - t)]
  unfold discount
  positivity

private theorem endpoint_sub {γ q t p₁ p₂ x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1)
    (hq : 0 ≤ q) (hγ : 0 ≤ γ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    endpoint γ q t p₁ x - endpoint γ q t p₂ x = q * (p₂ - p₁) * discount t x := by
  rw [slice_eq ht hp₁ hq hγ hx, slice_eq ht hp₂ hq hγ hx]
  unfold discount profile reciprocal anchor
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem endpoint_deriv_sub {γ q t p₁ p₂ x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    endpointDeriv γ q t p₁ x - endpointDeriv γ q t p₂ x =
      q * (p₂ - p₁) * discountDeriv t x := by
  unfold endpointDeriv discountDeriv profile profileDeriv reciprocal reciprocalDeriv anchor
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private noncomputable def critical (t : ℝ) : ℝ :=
  let v := Real.sqrt ((1 - Real.sqrt (1 - t)) / 2)
  v / (1 + v)

private theorem critical_pos {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < critical t := by
  have hroot : Real.sqrt (1 - t) < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [ht.1])
  have hv : 0 < Real.sqrt ((1 - Real.sqrt (1 - t)) / 2) := Real.sqrt_pos.2 (by linarith)
  unfold critical
  positivity

private theorem sign_discount {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (discountDeriv t x < 0 ↔ x < critical t) ∧
    (discountDeriv t x = 0 ↔ x = critical t) ∧
    (0 < discountDeriv t x ↔ critical t < x) := by
  let a := Real.sqrt (1 - t)
  let v := Real.sqrt ((1 - a) / 2)
  have ht0 := ht.1
  have ht1 := ht.2
  have hx0 := hx.1
  have hg := sub_pos.mpr hx.2
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith)
  have ha2 : a ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht1)
  have hv0 : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hv2 : v ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
  have hA : 0 < 8 - 2 * t := by linarith
  have ht_eq : t = 4 * outer t * v ^ 2 := by
    change t = 4 * ((1 + a) / 2) * v ^ 2
    rw [hv2]
    nlinarith only [ha2]
  have hfactor : discountDeriv t x =
      ((8 - 2 * t) * outer t * (x + v * (1 - x)) / (x ^ 2 * (1 - x) ^ 2)) *
        (x - v * (1 - x)) := by
    unfold discountDeriv
    conv_lhs => rw [show t / (4 * x ^ 2) = outer t * v ^ 2 / x ^ 2 by
      conv_lhs => rw [ht_eq]
      ring]
    field_simp [hx0.ne', hg.ne']
    ring
  have ho : 0 < outer t := by unfold outer; positivity
  have hcoef : 0 < (8 - 2 * t) * outer t * (x + v * (1 - x)) / (x ^ 2 * (1 - x) ^ 2) := by
    positivity
  have hvp : 0 < 1 + v := by positivity
  have hd : x - v * (1 - x) = (1 + v) * (x - critical t) := by
    change x - v * (1 - x) = (1 + v) * (x - v / (1 + v))
    field_simp [hvp.ne']
    ring
  rw [hfactor, hd, ← mul_assoc]
  have hp := mul_pos hcoef hvp
  have hneg : (8 - 2 * t) * outer t * (x + v * (1 - x)) / (x ^ 2 * (1 - x) ^ 2) *
      (1 + v) * (x - critical t) < 0 ↔ x - critical t < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left hp :
      _ * (x - critical t) < _ * 0 ↔ x - critical t < 0)
  rw [hneg, mul_eq_zero, mul_pos_iff_of_pos_left hp]
  simp [hp.ne', sub_neg, sub_eq_zero, sub_pos]

private noncomputable def allocationCost (γ η t p : ℝ) (z : ℝ × ℝ) : ℝ :=
  weightedCost (γ * η ^ 3 * p) (γ * η ^ 3 * (1 - p)) γ t z.1 z.2

private theorem localizes {γ η t p : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hηmax : η ≤ 1 / 32)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios) (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    z.2 = 1 ∧ z.1 ∈ Ioc (0 : ℝ) (1 / 4) := by
  let r := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
  have hden : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hsmall : 4 / (1 + Real.sqrt (1 - t)) ≤ (2 : ℝ) ^ (3 : ℝ) := by
    norm_num
    apply (div_le_iff₀ hden).mpr
    nlinarith [Real.sqrt_nonneg (1 - t)]
  have hr2 : r ≤ 2 := by
    have hr := Real.rpow_le_rpow (by positivity) hsmall (show 0 ≤ (1 : ℝ) / 3 by norm_num)
    rwa [← Real.rpow_mul (by norm_num), show 3 * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
  have hpt : 0 ≤ (1 + p) * t := by have := hp.1; have := ht.1; positivity
  let k := r ^ 2 * ((1 - (1 + p) * t / 4) - 4) / 6
  have hk : k ≤ 0 := by
    have hcoef : (1 - (1 + p) * t / 4) - 4 ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hcoef)
      (by norm_num)
  have h := weighted_tolerance_expansion hγ hη hηmax ht hp z hz hm
  have hx : |z.1 - r * η - k * η ^ 2| ≤ 182 * η ^ 3 := h.2.1
  have hx' := (abs_le.mp hx).2
  have hrη := mul_le_mul_of_nonneg_right hr2 hη.le
  have hkη := mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg η)
  have hη3 := pow_le_pow_left₀ hη.le hηmax 3
  exact ⟨h.1, hz.1, by linarith only [hx', hrη, hkη, hη3, hηmax]⟩

private theorem minimizing_derivative_zero {γ η t p : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios) (hy : z.2 = 1)
    (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    endpointDeriv γ (γ * η ^ 3) t p z.1 = 0 := by
  have hx : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  have hl : IsLocalMin (endpoint γ (γ * η ^ 3) t p) z.1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x hx'
    have h := hm (show (x, (1 : ℝ)) ∈ legalRatios from ⟨hx'.1, hx'.2, le_rfl⟩)
    change weightedCost (γ * η ^ 3 * p) (γ * η ^ 3 * (1 - p)) γ t z.1 z.2 ≤
      weightedCost (γ * η ^ 3 * p) (γ * η ^ 3 * (1 - p)) γ t x 1 at h
    rw [hy] at h
    exact h
  have hq : 0 ≤ γ * η ^ 3 := by positivity
  exact (endpoint_deriv ht hp hq hγ.le hx).deriv.symm.trans hl.deriv_eq_zero

private theorem finite_share_comparison {γ η t p₁ p₂ : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hηmax : η ≤ 1 / 32) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ legalRatios) (hz₂ : z₂ ∈ legalRatios)
    (hm₁ : IsMinOn (allocationCost γ η t p₁) legalRatios z₁)
    (hm₂ : IsMinOn (allocationCost γ η t p₂) legalRatios z₂) :
    allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ ∧
      (z₂.1 < z₁.1 ↔ z₁.1 < critical t) ∧
      (z₂.1 = z₁.1 ↔ z₁.1 = critical t) ∧
      (z₁.1 < z₂.1 ↔ critical t < z₁.1) := by
  let q := γ * η ^ 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hqγ : q < γ := by
    have hη' : η < 1 := by linarith
    exact mul_lt_of_lt_one_right hγ (pow_lt_one₀ hη.le hη' (by decide))
  have hfactor : 0 < q * (p₂ - p₁) := mul_pos hq (sub_pos.mpr hp)
  obtain ⟨hy₁, hloc₁⟩ := localizes hγ hη hηmax ht hp₁ hz₁ hm₁
  obtain ⟨hy₂, hloc₂⟩ := localizes hγ hη hηmax ht hp₂ hz₂ hm₂
  have hx : z₁.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz₁.1, hz₁.2.1.trans_le hz₁.2.2⟩
  have hval : allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ := by
    refine (hm₂ hz₁).trans_lt ?_
    change weightedCost (q * p₂) (q * (1 - p₂)) γ t z₁.1 z₁.2 <
      weightedCost (q * p₁) (q * (1 - p₁)) γ t z₁.1 z₁.2
    rw [hy₁]
    have h := endpoint_sub ht hp₁ hp₂ hq.le hγ.le hx
    have hpos := mul_pos hfactor (discount_pos ht hx)
    exact sub_pos.mp (h.trans_gt hpos)
  refine ⟨hval, ?_⟩
  have hf₁ := minimizing_derivative_zero hγ hη ht hp₁ hz₁ hy₁ hm₁
  have hf₂ := minimizing_derivative_zero hγ hη ht hp₂ hz₂ hy₂ hm₂
  let f := endpointDeriv γ q t p₂
  have hm := endpoint_strictMono_deriv ht hp₂ hq hqγ
  have hsub := endpoint_deriv_sub (γ := γ) (q := q) (p₁ := p₁) (p₂ := p₂) (t := t) hx
  change endpointDeriv γ (γ * η ^ 3) t p₁ z₁.1 - f z₁.1 = _ at hsub
  rw [hf₁, zero_sub] at hsub
  have hs := sign_discount ht hx
  have he₂ : f z₂.1 = 0 := hf₂
  have hnegative : f z₁.1 > 0 ↔ discountDeriv t z₁.1 < 0 := by
    have hh := (mul_lt_mul_iff_of_pos_left hfactor :
      _ * discountDeriv t z₁.1 < _ * 0 ↔ discountDeriv t z₁.1 < 0)
    rw [mul_zero, ← hsub, neg_lt_zero] at hh
    exact hh
  have hzero : f z₁.1 = 0 ↔ discountDeriv t z₁.1 = 0 := by
    rw [← neg_eq_zero, hsub, mul_eq_zero]
    simp [hfactor.ne']
  have hpositive : f z₁.1 < 0 ↔ 0 < discountDeriv t z₁.1 := by
    rw [← mul_pos_iff_of_pos_left hfactor, ← hsub]
    exact neg_pos.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs.1, ← hnegative, ← he₂]
    exact (hm.lt_iff_lt hloc₂ hloc₁).symm
  · rw [← hs.2.1, ← hzero, ← he₂]
    exact ⟨fun h => congrArg f h.symm, fun h => (hm.injOn hloc₁ hloc₂ h).symm⟩
  · rw [← hs.2.2, ← hpositive, ← he₂]
    exact (hm.lt_iff_lt hloc₁ hloc₂).symm

private theorem phase_test {γ η t p₁ p₂ : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hηmax : η ≤ 1 / 32) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ legalRatios) (hz₂ : z₂ ∈ legalRatios)
    (hm₁ : IsMinOn (allocationCost γ η t p₁) legalRatios z₁)
    (hm₂ : IsMinOn (allocationCost γ η t p₂) legalRatios z₂) :
    allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ ∧
      (1 / 4 < critical t → z₂.1 < z₁.1) ∧
      (critical t ≤ 1 / 4 →
        let slope := deriv (fun x => weightedCost 0 (γ * η ^ 3) γ t x 1) (critical t)
        (z₂.1 < z₁.1 ↔ 0 < slope) ∧ (z₂.1 = z₁.1 ↔ slope = 0) ∧ (z₁.1 < z₂.1 ↔ slope < 0)) := by
  let q := γ * η ^ 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hqγ : q < γ := by
    have hη' : η < 1 := by linarith
    exact mul_lt_of_lt_one_right hγ (pow_lt_one₀ hη.le hη' (by decide))
  obtain ⟨hy₁, hloc₁⟩ := localizes hγ hη hηmax ht hp₁ hz₁ hm₁
  obtain ⟨hval, hinc, hsame, hdec⟩ := finite_share_comparison hγ hη hηmax ht hp₁ hp₂ hp
    hz₁ hz₂ hm₁ hm₂
  refine ⟨hval, fun h => hinc.mpr (hloc₁.2.trans_lt h), ?_⟩
  intro hcrit
  let c := critical t
  have hc : c ∈ Ioc (0 : ℝ) (1 / 4) := ⟨critical_pos ht, hcrit⟩
  have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, hc.2.trans_lt (by norm_num)⟩
  let f := endpointDeriv γ q t p₁
  have hf := endpoint_strictMono_deriv ht hp₁ hq hqγ
  have hzero : f z₁.1 = 0 := minimizing_derivative_zero hγ hη ht hp₁ hz₁ hy₁ hm₁
  have hδ := (sign_discount ht hc').2.1.mpr rfl
  have hd := endpoint_deriv_sub (γ := γ) (q := q) (t := t) (p₁ := 0) (p₂ := p₁) hc'
  rw [hδ, mul_zero, sub_eq_zero] at hd
  have hinner : HasDerivAt (fun x => weightedCost 0 (γ * η ^ 3) γ t x 1) (f c) c := by
    have h := endpoint_deriv ht (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) hq.le hγ.le hc'
    rw [hd] at h
    change HasDerivAt (fun x => weightedCost (q * 0) (q * (1 - 0)) γ t x 1) (f c) c at h
    simpa only [mul_zero, sub_zero, mul_one] using h
  dsimp only
  change (z₂.1 < z₁.1 ↔ 0 < deriv (fun x => weightedCost 0 (γ * η ^ 3) γ t x 1) c) ∧
    (z₂.1 = z₁.1 ↔ deriv (fun x => weightedCost 0 (γ * η ^ 3) γ t x 1) c = 0) ∧
    (z₁.1 < z₂.1 ↔ deriv (fun x => weightedCost 0 (γ * η ^ 3) γ t x 1) c < 0)
  rw [hinner.deriv, ← hzero]
  exact ⟨hinc.trans (hf.lt_iff_lt hloc₁ hc).symm,
    hsame.trans ⟨fun h => (congrArg f h).symm, fun h => (hf.injOn hc hloc₁ h).symm⟩,
    hdec.trans (hf.lt_iff_lt hc hloc₁).symm⟩

private noncomputable def s (v : ℝ) : ℝ := Real.sqrt (1 - 4 * v ^ 3 * (1 - v))
private noncomputable def bracket (v : ℝ) : ℝ := (2 - v) * (1 + v) / (v ^ 3 * (1 - v))
private noncomputable def threshold (v : ℝ) : ℝ :=
  bracket v * ((1 + s v) / 2) + (1 + v) / s v

private theorem s_bounds {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    s v ∈ Icc (3 / 4) 1 := by
  have hv0 := hv.1
  have hpow := pow_le_pow_left₀ hv0.le hv.2 3
  have hzero : 0 ≤ 4 * v ^ 3 * (1 - v) := by
    have : 0 ≤ 1 - v := by linarith [hv.2]
    positivity
  have htop : 4 * v ^ 3 * (1 - v) ≤ 4 / 27 := by
    have h := mul_le_mul_of_nonneg_left (show 1 - v ≤ 1 by linarith [hv.1])
      (show 0 ≤ v ^ 3 by positivity)
    nlinarith only [hpow, h]
  unfold s
  exact ⟨(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith),
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)⟩

private theorem s_derivative {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    HasDerivAt s (-(2 * v ^ 2 * (3 - 4 * v)) / s v) v := by
  have hs := s_bounds hv
  have hs0 : 0 < s v := by linarith [hs.1]
  have hrad : 1 - 4 * v ^ 3 * (1 - v) ≠ 0 := by
    intro h
    unfold s at hs0
    rw [h, Real.sqrt_zero] at hs0
    exact (lt_irrefl (0 : ℝ)) hs0
  have hz := hasDerivAt_id v
  have hg := ((hz.pow 3).const_mul 4 |>.mul (hz.const_sub 1)).const_sub 1
  have h := (Real.hasDerivAt_sqrt hrad).comp v hg
  change HasDerivAt s ((1 / (2 * s v)) * (-(4 * (3 * v ^ 2 * 1) * (1 - v) + 4 * v ^ 3 * -1))) v at h
  convert h using 1
  field_simp [hs0.ne']
  ring

private theorem bracket_derivative {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    HasDerivAt bracket (bracket v * (-(1 / (2 - v)) + 1 / (1 + v) - 3 / v + 1 / (1 - v))) v := by
  have hz := hasDerivAt_id v
  have hgap : 0 < 1 - v := by linarith [hv.2]
  have hlarge : 0 < 2 - v := by linarith [hv.2]
  have hplus : 0 < 1 + v := by linarith [hv.1]
  have h := ((hz.const_sub 2).mul (hz.const_add 1)).div
    ((hz.pow 3).mul (hz.const_sub 1)) (mul_ne_zero (pow_ne_zero _ hv.1.ne') hgap.ne')
  convert h using 1
  · rfl
  · unfold bracket
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hv.1.ne', hgap.ne', hlarge.ne', hplus.ne']
    ring

private theorem threshold_has_negative_derivative {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    ∃ derivative < 0, HasDerivAt threshold derivative v := by
  let b := bracket v
  let root := s v
  let ℓ := -(1 / (2 - v)) + 1 / (1 + v) - 3 / v + 1 / (1 - v)
  let d := -(2 * v ^ 2 * (3 - 4 * v)) / root
  have hroot := s_bounds hv
  have hroot0 : 0 < root := by dsimp [root]; linarith [hroot.1]
  have hv0 := hv.1
  have hv1 := hv.2
  have hgap : 0 < 1 - v := by linarith
  have hplus : 0 < 1 + v := by linarith
  have hlarge : 0 < 2 - v := by linarith
  have hb : 45 ≤ b := by
    have hpow := pow_le_pow_left₀ hv0.le hv1 3
    have hden : 0 < v ^ 3 * (1 - v) := by positivity
    have hdenBound := mul_le_mul_of_nonneg_left (show 1 - v ≤ 1 by linarith) (pow_nonneg hv0.le 3)
    have hnumBound := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + v by linarith) hlarge.le
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hpow, hdenBound, hnumBound, hv1]
  have hℓ : ℓ ≤ -(13 / 2) := by
    have hfirst : 0 ≤ 1 / (2 - v) := by positivity
    have hsecond : 1 / (1 + v) ≤ 1 := by
      apply (div_le_iff₀ hplus).mpr
      linarith
    have hthird : 9 ≤ 3 / v := by
      apply (le_div_iff₀ hv0).mpr
      linarith
    have hfourth : 1 / (1 - v) ≤ 3 / 2 := by
      apply (div_le_iff₀ hgap).mpr
      linarith
    dsimp [ℓ]
    linarith
  have hd0 : d ≤ 0 := by
    have hcoef : 0 ≤ 3 - 4 * v := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hroot0.le
  have hd : -d ≤ 8 / 9 := by
    have hpow := pow_le_pow_left₀ hv0.le hv1 2
    have hnum : 2 * v ^ 2 * (3 - 4 * v) ≤ (2 / 3 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show 3 - 4 * v ≤ 3 by linarith)
        (show 0 ≤ 2 * v ^ 2 by positivity)
      nlinarith only [h, hpow]
    dsimp [d]
    rw [neg_div, neg_neg]
    apply (div_le_iff₀ hroot0).mpr
    have hbnd : 3 / 4 ≤ root := hroot.1
    linarith
  have hfirst : b * ℓ * ((1 + root) / 2) ≤ -(585 / 4) := by
    have hb0 : 0 ≤ b := by linarith
    have hneg : 0 ≤ -ℓ := by linarith
    have hhalf : 1 / 2 ≤ (1 + root) / 2 := by linarith
    have hprod : 45 * (13 / 2 : ℝ) ≤ b * -ℓ :=
      mul_le_mul hb (by linarith) (by norm_num) hb0
    have hbound := mul_le_mul hprod hhalf (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (mul_nonneg hb0 hneg)
    nlinarith only [hbound]
  have hmiddle : b * (d / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hlast : (1 * root - (1 + v) * d) / root ^ 2 ≤ 6 := by
    have hplus_le : 1 + v ≤ 4 / 3 := by linarith
    have hbound := mul_le_mul hplus_le hd (by linarith : 0 ≤ -d)
      (by norm_num : 0 ≤ (4 / 3 : ℝ))
    have hrootUpper : root ≤ 1 := hroot.2
    have hrootLower : 3 / 4 ≤ root := hroot.1
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3 / 4 by norm_num) hrootLower 2
    apply (div_le_iff₀ (sq_pos_of_pos hroot0)).mpr
    nlinarith only [hbound, hrootUpper, hsq]
  let derivative := b * ℓ * ((1 + root) / 2) + b * (d / 2) + (1 * root - (1 + v) * d) / root ^ 2
  refine ⟨derivative, by dsimp only [derivative]; linarith only [hfirst, hmiddle, hlast], ?_⟩
  have hroot' := s_derivative hv
  have hb' := bracket_derivative hv
  have h := (hb'.mul ((hroot'.const_add 1).div_const 2)).add
    (((hasDerivAt_id v).const_add 1).div hroot' hroot0.ne')
  convert h using 1
  · rfl
  · change b * ℓ * ((1 + root) / 2) + b * (d / 2) + (1 * root - (1 + v) * d) / root ^ 2 = _
    dsimp only [b, root, ℓ, d, id_eq]

private theorem threshold_strictAnti : StrictAntiOn threshold (Ioc 0 (1 / 3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro v hv
    obtain ⟨_, _, h⟩ := threshold_has_negative_derivative hv
    exact h.continuousAt.continuousWithinAt
  · intro v hv
    obtain ⟨_, hd, h⟩ := threshold_has_negative_derivative (interior_subset hv)
    rwa [h.deriv]

private noncomputable def scaledThreshold (v : ℝ) : ℝ :=
  (2 - v) * (1 + v) / (1 - v) * ((1 + s v) / 2) + v ^ 3 * ((1 + v) / s v)

private theorem scaledThreshold_continuousAt {v : ℝ} (hs : s v ≠ 0) (hg : 1 - v ≠ 0) :
    ContinuousAt scaledThreshold v := by
  have hs' : ContinuousAt s v := by unfold s; fun_prop
  have hid : ContinuousAt (fun v : ℝ => v) v := continuousAt_id
  have hden := ((continuousAt_const (y := (1 : ℝ))).sub hid)
  unfold scaledThreshold
  exact (((((continuousAt_const (y := (2 : ℝ))).sub hid).mul
      ((continuousAt_const (y := (1 : ℝ))).add hid)).div hden hg).mul
    (((continuousAt_const (y := (1 : ℝ))).add hs').div_const 2)).add
    ((hid.pow 3).mul (((continuousAt_const (y := (1 : ℝ))).add hid).div hs' hs))

private theorem scaledThreshold_eq {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    scaledThreshold v = v ^ 3 * threshold v := by
  have hs := (s_bounds hv).1
  have hs0 : 0 < s v := by linarith
  have hgap : 0 < 1 - v := by linarith [hv.2]
  unfold scaledThreshold threshold bracket
  field_simp [hv.1.ne', hgap.ne', hs0.ne']

private theorem scaledThreshold_bound {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    scaledThreshold v ≤ 4 := by
  have hv0 := hv.1
  have hv1 := hv.2
  have hs := s_bounds hv
  have hs0 : 0 < s v := by linarith [hs.1]
  have hgap : 0 < 1 - v := by linarith
  have hfirst : (2 - v) * (1 + v) / (1 - v) ≤ 7 / 2 := by
    apply (div_le_iff₀ hgap).mpr
    have hmul := mul_nonneg (sub_nonneg.mpr hv1) (show 0 ≤ 9 / 2 - v - 1 / 3 by linarith)
    nlinarith only [hmul]
  have hv2 : 0 ≤ 2 - v := by linarith
  have hvplus : 0 ≤ 1 + v := by linarith
  have hfirst' : (2 - v) * (1 + v) / (1 - v) * ((1 + s v) / 2) ≤ 7 / 2 := by
    have hhalf : (1 + s v) / 2 ≤ 1 := by linarith [hs.2]
    exact (mul_le_of_le_one_right (by positivity) hhalf).trans hfirst
  have hsecond : (1 + v) / s v ≤ 2 := by
    apply (div_le_iff₀ hs0).mpr
    linarith [hs.1]
  have hthird := mul_le_mul (pow_le_pow_left₀ hv0.le hv1 3) hsecond
    (by positivity : 0 ≤ (1 + v) / s v) (by norm_num)
  unfold scaledThreshold
  linarith only [hfirst', hthird]

private theorem crossover_exists_unique {η : ℝ} (hη : 0 < η) (hηmax : η ≤ 1 / 32) :
    ∃! v : ℝ, v ∈ Ioc 0 (1 / 3) ∧ threshold v = (η ^ 3)⁻¹ := by
  let f : ℝ → ℝ := fun v => v ^ 3 - η ^ 3 * scaledThreshold v
  have hη3 := pow_pos hη 3
  have hc : ContinuousOn f (Icc 0 (1 / 3)) := by
    intro v hv
    have hs : 0 < s v := by
      rcases hv.1.lt_or_eq with hv0 | hv0
      · have := (s_bounds ⟨hv0, hv.2⟩).1
        linarith
      · subst v
        norm_num [s]
    have hgap : 0 < 1 - v := by linarith [hv.2]
    exact ((continuousAt_id.pow 3).sub (continuousAt_const.mul
      (scaledThreshold_continuousAt hs.ne' hgap.ne'))).continuousWithinAt
  have hzero : f 0 < 0 := by
    dsimp [f, scaledThreshold, s]
    norm_num
    positivity
  have hone : 0 < f (1 / 3) := by
    have hb := scaledThreshold_bound (v := 1 / 3) (by constructor <;> norm_num)
    have hsmall := pow_le_pow_left₀ hη.le hηmax 3
    have hbound := mul_le_mul_of_nonneg_left hb hη3.le
    dsimp [f]
    nlinarith only [hsmall, hbound]
  obtain ⟨v, hv, hf⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 3 by norm_num) hc
    (show (0 : ℝ) ∈ Icc (f 0) (f (1 / 3)) from ⟨hzero.le, hone.le⟩)
  have hv' : v ∈ Ioc 0 (1 / 3) := ⟨lt_of_le_of_ne hv.1 (by
    intro heq
    subst v
    exact hzero.ne hf), hv.2⟩
  have hv3 := pow_pos hv'.1 3
  have hcalc : η ^ 3 * (v ^ 3 * threshold v) = v ^ 3 := by
    dsimp [f] at hf
    rw [← scaledThreshold_eq hv']
    linarith only [hf]
  have hval : threshold v = (η ^ 3)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hη3.ne').mpr
    apply mul_left_cancel₀ hv3.ne'
    calc
      v ^ 3 * (threshold v * η ^ 3) = η ^ 3 * (v ^ 3 * threshold v) := by ring
      _ = v ^ 3 * 1 := hcalc.trans (mul_one _).symm
  exact ⟨v, ⟨hv', hval⟩, fun w hw =>
    threshold_strictAnti.injOn hw.1 hv' (hw.2.trans hval.symm)⟩

private noncomputable def scaleFromCritical (v : ℝ) : ℝ :=
  4 * v ^ 2 * (1 - v ^ 2)

private theorem scaleFromCritical_range {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    scaleFromCritical v ∈ Ioc 0 1 := by
  have hv0 := hv.1
  have hv1 := hv.2
  have hsq := pow_le_pow_left₀ hv0.le hv1 2
  have hgap : 0 < 1 - v ^ 2 := by linarith
  constructor
  · unfold scaleFromCritical
    positivity
  · unfold scaleFromCritical
    nlinarith only [sq_nonneg (1 - 2 * v ^ 2)]

private theorem critical_coordinate {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    Real.sqrt (1 - scaleFromCritical v) = 1 - 2 * v ^ 2 ∧
      critical (scaleFromCritical v) = v / (1 + v) := by
  have hsq := pow_le_pow_left₀ hv.1.le hv.2 2
  have hn : 0 ≤ 1 - 2 * v ^ 2 := by linarith
  have hs : Real.sqrt (1 - scaleFromCritical v) = 1 - 2 * v ^ 2 := by
    rw [show 1 - scaleFromCritical v = (1 - 2 * v ^ 2) ^ 2 by unfold scaleFromCritical; ring]
    exact Real.sqrt_sq hn
  refine ⟨hs, ?_⟩
  unfold critical
  rw [hs, show (1 - (1 - 2 * v ^ 2)) / 2 = v ^ 2 by ring, Real.sqrt_sq hv.1.le]

private theorem critical_derivative_formula {γ η v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (1 / 3)) :
    let t := scaleFromCritical v
    let x := critical t
    endpointDeriv γ (γ * η ^ 3) t 0 x =
      (8 - 2 * t) * γ * (1 - v ^ 2) / (1 - x) ^ 2 * (1 - η ^ 3 * threshold v) := by
  dsimp only
  let t := scaleFromCritical v
  let x := critical t
  have hcoord := critical_coordinate hv
  have hx : x = v / (1 + v) := hcoord.2
  have hvp : 0 < 1 + v := by linarith [hv.1]
  have hvm : 0 < 1 - v := by linarith [hv.2]
  have hs0 : 0 < s v := by
    have := (s_bounds hv).1
    linarith
  have hr : Real.sqrt (1 - t * x) = s v := by
    congr 1
    rw [hx]
    unfold t scaleFromCritical
    field_simp [hvp.ne']
    ring
  have ho : outer t = 1 - v ^ 2 := by
    unfold outer
    change (1 + Real.sqrt (1 - scaleFromCritical v)) / 2 = _
    rw [hcoord.1]
    ring
  change endpointDeriv γ (γ * η ^ 3) t 0 x =
    (8 - 2 * t) * γ * (1 - v ^ 2) / (1 - x) ^ 2 * (1 - η ^ 3 * threshold v)
  unfold endpointDeriv profile profileDeriv reciprocal reciprocalDeriv threshold bracket
  rw [ho, hr, hx]
  unfold t scaleFromCritical
  norm_num only [mul_zero, zero_mul, sub_zero]
  have d₁ : 1 - v / (1 + v) = 1 / (1 + v) := by
    field_simp [hvp.ne']
    ring
  rw [d₁]
  field_simp [hv.1.ne', hvp.ne', hvm.ne', hs0.ne']
  ring

private noncomputable def criticalParameter (t : ℝ) : ℝ :=
  Real.sqrt ((1 - Real.sqrt (1 - t)) / 2)

private theorem critical_parameter {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    let v := criticalParameter t
    0 < v ∧ v ^ 2 ≤ 1 / 2 ∧ t = scaleFromCritical v ∧
      (critical t ≤ 1 / 4 ↔ v ≤ 1 / 3) := by
  dsimp only
  let a := Real.sqrt (1 - t)
  let v := criticalParameter t
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [ht.1])
  have ha2 : a ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have hv0 : 0 < v := Real.sqrt_pos.2 (by change 0 < (1 - a) / 2; linarith)
  have hv2 : v ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
  have hvp : 0 < 1 + v := by positivity
  refine ⟨hv0, by linarith, ?_, ?_⟩
  · unfold scaleFromCritical
    change t = 4 * v ^ 2 * (1 - v ^ 2)
    rw [hv2]
    nlinarith only [ha2]
  · change v / (1 + v) ≤ 1 / 4 ↔ v ≤ 1 / 3
    rw [div_le_iff₀ hvp]
    constructor <;> intro h <;> linarith

private theorem scale_order {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hv₂ : v ^ 2 ≤ 1 / 2) (hw₂ : w ^ 2 ≤ 1 / 2) :
    scaleFromCritical v < scaleFromCritical w ↔ v < w := by
  have hstep {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ^ 2 ≤ 1 / 2) :
      scaleFromCritical a < scaleFromCritical b := by
    have hd := pow_lt_pow_left₀ hab ha.le (by decide : 2 ≠ 0)
    have hpos : 0 < 1 - a ^ 2 - b ^ 2 := by linarith
    have hprod := mul_pos (sub_pos.mpr hd) hpos
    unfold scaleFromCritical
    linarith only [show 4 * (b ^ 2 - a ^ 2) * (1 - a ^ 2 - b ^ 2) =
      4 * b ^ 2 * (1 - b ^ 2) - 4 * a ^ 2 * (1 - a ^ 2) by ring, hprod]
  refine ⟨fun hscale => ?_, fun h => hstep hv h hw₂⟩
  by_contra! h
  rcases h.lt_or_eq with hlt | heq
  · exact (not_lt_of_ge (hstep hw hlt hv₂).le) hscale
  · exact (lt_irrefl _) (heq ▸ hscale)

private theorem critical_slope_equiv {γ η t : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hc : critical t ≤ 1 / 4) :
    let f := deriv (fun x => weightedCost 0 (γ * η ^ 3) γ t x 1) (critical t)
    let v := criticalParameter t
    (f = 0 ↔ threshold v = (η ^ 3)⁻¹) ∧
      (0 < f ↔ threshold v < (η ^ 3)⁻¹) ∧ (f < 0 ↔ (η ^ 3)⁻¹ < threshold v) := by
  dsimp only
  let v := criticalParameter t
  have ⟨hv0, hv₂, hscale, hiv⟩ := critical_parameter ht
  have hv : v ∈ Ioc (0 : ℝ) (1 / 3) := ⟨hv0, hiv.mp hc⟩
  have hcrit : critical t ∈ Ioo (0 : ℝ) 1 :=
    ⟨critical_pos ht, hc.trans_lt (by norm_num)⟩
  have hq : 0 ≤ γ * η ^ 3 := by positivity
  have hd := endpoint_deriv ht (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) hq hγ.le hcrit
  change HasDerivAt (fun x => weightedCost ((γ * η ^ 3) * 0) ((γ * η ^ 3) * (1 - 0))
    γ t x 1) _ _ at hd
  simp only [mul_zero, sub_zero, mul_one] at hd
  rw [hd.deriv]
  have hformula := critical_derivative_formula (γ := γ) (η := η) hv
  dsimp only at hformula
  rw [← hscale] at hformula
  rw [hformula]
  have ht1 := ht.2
  have hk : 0 < (8 - 2 * t) * γ * (1 - v ^ 2) / (1 - critical t) ^ 2 := by
    have ha : 0 < 8 - 2 * t := by linarith
    have hb : 0 < 1 - v ^ 2 := by change v ^ 2 ≤ 1 / 2 at hv₂; linarith
    have hg := sub_pos.mpr hcrit.2
    positivity
  have hη3 : 0 < η ^ 3 := pow_pos hη 3
  rw [mul_eq_zero, mul_pos_iff_of_pos_left hk, or_iff_right hk.ne']
  have hneg := (mul_lt_mul_iff_of_pos_left hk :
    _ * (1 - η ^ 3 * threshold v) < _ * 0 ↔ 1 - η ^ 3 * threshold v < 0)
  rw [mul_zero] at hneg
  rw [hneg, ← one_div, lt_div_iff₀ hη3, div_lt_iff₀ hη3, eq_div_iff hη3.ne']
  constructor
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> constructor <;> intro h <;> linarith only [h]

private theorem threshold_orders {η v₀ : ℝ} (hη : 0 < η) (hηmax : η ≤ 1 / 32)
    (hv₀ : v₀ ∈ Ioc (0 : ℝ) (1 / 3)) (hval₀ : threshold v₀ = (η ^ 3)⁻¹) :
    let t₀ := scaleFromCritical v₀
    ∀ {γ t p₁ p₂ : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
      p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
      ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
      IsMinOn (allocationCost γ η t p₁) legalRatios z₁ →
      IsMinOn (allocationCost γ η t p₂) legalRatios z₂ →
      allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ ∧
      (z₂.1 < z₁.1 ↔ t₀ < t) ∧ (z₂.1 = z₁.1 ↔ t₀ = t) ∧
      (z₁.1 < z₂.1 ↔ t < t₀) := by
  dsimp only
  let t₀ := scaleFromCritical v₀
  have hv₀sq : v₀ ^ 2 ≤ 1 / 2 :=
    (pow_le_pow_left₀ hv₀.1.le hv₀.2 2).trans (by norm_num)
  intro γ t p₁ p₂ hγ ht hp₁ hp₂ hp z₁ z₂ hz₁ hz₂ hm₁ hm₂
  obtain ⟨hcost, hfar, hnear⟩ := phase_test hγ hη hηmax ht hp₁ hp₂ hp hz₁ hz₂ hm₁ hm₂
  let v := criticalParameter t
  obtain ⟨hv, hvsq, hscale, hx⟩ := critical_parameter ht
  have hlt : t₀ < t ↔ v₀ < v := hscale ▸ scale_order hv₀.1 hv hv₀sq hvsq
  have hgt : t < t₀ ↔ v < v₀ := hscale ▸ scale_order hv hv₀.1 hvsq hv₀sq
  have heq : t₀ = t ↔ v₀ = v := by
    simp only [eq_iff_le_not_lt, ← not_lt, hlt, hgt]
  refine ⟨hcost, ?_⟩
  by_cases hc : critical t ≤ 1 / 4
  · have hv' : v ∈ Ioc (0 : ℝ) (1 / 3) := ⟨hv, hx.mp hc⟩
    have ⟨hzero, hpos, hneg⟩ := critical_slope_equiv hγ hη ht hc
    have ⟨ha, hb, hd⟩ := hnear hc
    rw [← hval₀] at hzero hpos hneg
    exact ⟨ha.trans (hpos.trans ((threshold_strictAnti.lt_iff_gt hv' hv₀).trans hlt.symm)),
      hb.trans (hzero.trans (Iff.trans
        ⟨fun h => (threshold_strictAnti.injOn hv' hv₀ h).symm, fun h => congrArg threshold h.symm⟩
        heq.symm)),
      hd.trans (hneg.trans ((threshold_strictAnti.lt_iff_gt hv₀ hv').trans hgt.symm))⟩
  · have hbefore : t₀ < t := hlt.mpr (hv₀.2.trans_lt (lt_of_not_ge fun h => hc (hx.mpr h)))
    have horder := hfar (lt_of_not_ge hc)
    exact ⟨⟨fun _ => hbefore, fun _ => horder⟩,
      ⟨fun h => (ne_of_lt horder) h |>.elim, fun h => (ne_of_lt hbefore) h |>.elim⟩,
      ⟨fun h => (not_lt_of_ge horder.le) h |>.elim,
        fun h => (not_lt_of_ge hbefore.le) h |>.elim⟩⟩

private theorem selected_root_asymptotic {v : ℝ → ℝ}
    (hv : ∀ η ∈ Ioc (0 : ℝ) (1 / 32),
      v η ∈ Ioc 0 (1 / 3) ∧ threshold (v η) = (η ^ 3)⁻¹) :
    Tendsto (fun η => scaleFromCritical (v η) / η ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * (2 : ℝ) ^ ((2 : ℝ) / 3))) := by
  have hnear : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 32) :=
    Ioc_mem_nhdsGT (by norm_num)
  have heq (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 32)) :
      (v η) ^ 3 = η ^ 3 * scaledThreshold (v η) := by
    rw [scaledThreshold_eq (hv η hη).1, (hv η hη).2]
    field_simp [hη.1.ne']
  have hsize (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 32)) : v η ≤ 2 * η := by
    have hb := mul_le_mul_of_nonneg_left (scaledThreshold_bound (hv η hη).1)
      (pow_nonneg hη.1.le 3)
    rw [← heq η hη] at hb
    apply le_of_not_gt
    intro h
    have hcube := pow_lt_pow_left₀ h (show 0 ≤ 2 * η from mul_nonneg (by norm_num) hη.1.le) (by decide : 3 ≠ 0)
    nlinarith only [hcube, hb, pow_nonneg hη.1.le 3]
  have hη0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hv0 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun η : ℝ => 2 * η) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hη0.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hnear.mono fun η hη => (hv η hη).1.1.le) (hnear.mono hsize)
  have hS0 : scaledThreshold (0 : ℝ) = 2 := by norm_num [scaledThreshold, s]
  have hS : ContinuousAt scaledThreshold (0 : ℝ) :=
    scaledThreshold_continuousAt (by norm_num [s]) (by norm_num)
  have hlimit : Tendsto (fun η => scaledThreshold (v η)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    rw [← hS0]
    exact hS.tendsto.comp hv0
  have hpower := (Real.continuousAt_rpow_const 2 ((2 : ℝ) / 3) (Or.inr (by norm_num))).tendsto.comp hlimit
  have hregular := (tendsto_const_nhds (x := (1 : ℝ))).sub (hv0.pow 2)
  have hh := (hpower.const_mul (4 : ℝ)).mul hregular
  have hh' : Tendsto (fun η => 4 * scaledThreshold (v η) ^ ((2 : ℝ) / 3) * (1 - v η ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * (2 : ℝ) ^ ((2 : ℝ) / 3))) := by
    simpa only [zero_pow (show 2 ≠ 0 by decide), sub_zero, mul_one, Function.comp_apply] using hh
  apply hh'.congr'
  filter_upwards [hnear] with η hη
  have hη0 := hη.1
  have hv0' := (hv η hη).1.1
  have hdiv0 : 0 ≤ v η / η := (div_pos hv0' hη0).le
  have hcube : (v η / η) ^ 3 = scaledThreshold (v η) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hη0.ne')]
    exact (heq η hη).trans (mul_comm _ _)
  have hpow : scaledThreshold (v η) ^ ((2 : ℝ) / 3) = (v η / η) ^ 2 := by
    rw [← hcube, ← Real.rpow_natCast, ← Real.rpow_mul hdiv0]
    norm_num [Real.rpow_two]
  rw [hpow, div_pow]
  unfold scaleFromCritical
  ring

/-- The unique threshold for reversal of the inner ratio is independent of the tolerance shares. -/
theorem weighted_anchor_share_crossover :
    ∃ scale : ℝ → ℝ,
      Tendsto (fun η => scale η / η ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (4 * (2 : ℝ) ^ ((2 : ℝ) / 3))) ∧
      ∀ η ∈ Ioc (0 : ℝ) (1 / 32), scale η ∈ Ioc (0 : ℝ) 1 ∧
        ∀ {γ t p₁ p₂ : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
          p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
          let cost := fun a : ℝ × (ℝ × ℝ) =>
            weightedCost (γ * η ^ 3 * a.1) (γ * η ^ 3 * (1 - a.1)) γ t a.2.1 a.2.2
          ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
            IsMinOn (fun z => cost (p₁, z)) legalRatios z₁ →
            IsMinOn (fun z => cost (p₂, z)) legalRatios z₂ → cost (p₂, z₂) < cost (p₁, z₁) ∧
              (z₂.1 < z₁.1 ↔ scale η < t) ∧ (z₂.1 = z₁.1 ↔ scale η = t) ∧
              (z₁.1 < z₂.1 ↔ t < scale η) := by
  classical
  let v : ℝ → ℝ := fun η => if h : η ∈ Ioc (0 : ℝ) (1 / 32) then
    Classical.choose (crossover_exists_unique h.1 h.2).exists else 0
  have hv (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 32)) :
      v η ∈ Ioc 0 (1 / 3) ∧ threshold (v η) = (η ^ 3)⁻¹ := by
    dsimp only [v]
    rw [dite_eq_left hη]
    exact Classical.choose_spec (crossover_exists_unique hη.1 hη.2).exists
  refine ⟨fun η => scaleFromCritical (v η), selected_root_asymptotic hv, ?_⟩
  intro η hη
  exact ⟨scaleFromCritical_range (hv η hη).1,
    threshold_orders hη.1 hη.2 (hv η hη).1 (hv η hη).2⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
