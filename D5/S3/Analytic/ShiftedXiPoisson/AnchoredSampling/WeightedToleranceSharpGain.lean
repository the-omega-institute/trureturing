/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real]
   utility: none
   digest: A fixed-total increase in anchor tolerance has a sharp uniform cost gain. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
import Mathlib.Tactic

/-! The weighted cost gain is controlled over the complete legal sampling triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain

private theorem sharpGainPolynomialPositive {v : ℝ} (h₀ : 0 < v) (h₁ : v ≤ 3 / 4) :
    0 < 2 - 4*v^2 - 3*v^3 + 4*v^4 + 4*v^5 - 2*v^6 - 2*v^7 := by
  have hd : 0 ≤ 3 / 4 - v := sub_nonneg.mpr h₁
  calc
    0 < (32768 / 2187 : ℝ) * v ^ 0 * (3 / 4 - v) ^ 7 +
      (229376 / 2187 : ℝ) * v ^ 1 * (3 / 4 - v) ^ 6 +
      (217088 / 729 : ℝ) * v ^ 2 * (3 / 4 - v) ^ 5 +
      (941824 / 2187 : ℝ) * v ^ 3 * (3 / 4 - v) ^ 4 +
      (716032 / 2187 : ℝ) * v ^ 4 * (3 / 4 - v) ^ 3 +
      (90944 / 729 : ℝ) * v ^ 5 * (3 / 4 - v) ^ 2 +
      (49592 / 2187 : ℝ) * v ^ 6 * (3 / 4 - v) ^ 1 +
      (1250 / 2187 : ℝ) * v ^ 7 * (3 / 4 - v) ^ 0 := by positivity
    _ = _ := by ring

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (discount anchor outer criticalParameter critical_parameter scaleFromCritical)

private theorem sharpGainEndpointBound {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 8 < discount t x := by
  let v := criticalParameter t
  have hv0 : 0 < v := (critical_parameter ht).1
  have hv₂ : v ^ 2 ≤ 1 / 2 := (critical_parameter ht).2.1
  have hv₃ : v ≤ 3 / 4 := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (show 0 < v + 3 / 4 by positivity)
    nlinarith only [hmul, hv₂]
  have ht' : t = 4 * v ^ 2 * (1 - v ^ 2) := (critical_parameter ht).2.2.1
  have hrad : 1 - t = (1 - 2 * v ^ 2) ^ 2 := by rw [ht']; ring
  have hsqrt : Real.sqrt (1 - t) = 1 - 2 * v ^ 2 := by
    rw [hrad, Real.sqrt_sq (by linarith only [hv₂])]
  have houter : outer t = 1 - v ^ 2 := by unfold outer; rw [hsqrt]; ring
  have hgap : 0 < 1 - x := sub_pos.mpr hx.2
  have hv' : 0 < 1 - v ^ 2 := by linarith only [hv₂]
  have hratio : t / (4 * x) + outer t / (1 - x) -
      (1 - v ^ 2) * (1 + v) ^ 2 =
        (1 - v ^ 2) * ((1 + v) * x - v) ^ 2 / (x * (1 - x)) := by
    rw [houter, ht']
    field_simp [hx.1.ne', hgap.ne']
    ring
  have hratio_le : (1 - v ^ 2) * (1 + v) ^ 2 ≤ t / (4 * x) + outer t / (1 - x) := by
    apply sub_nonneg.mp
    rw [hratio]
    have := hx.1
    positivity
  have hfactor : 0 ≤ 8 - 2 * t := by linarith [ht.2]
  have hbound := mul_le_mul_of_nonneg_left hratio_le hfactor
  have hpoly := sharpGainPolynomialPositive hv0 hv₃
  have hexcess : (8 - 2 * t) * ((1 - v ^ 2) * (1 + v) ^ 2) + 2 * t * anchor t - 8 =
      8 * v * (2 - 4*v^2 - 3*v^3 + 4*v^4 + 4*v^5 - 2*v^6 - 2*v^7) := by
    unfold anchor
    rw [houter, ht']
    ring
  have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hv0) hpoly
  unfold discount
  linarith only [hbound, hexcess, hpos]


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (weightedCost_eq_transformed physicalDepth)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover (endpoint endpoint_sub)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)

private theorem geometry_resize {α β γ t x y : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    y ^ 3 * weightedCost α β γ t x y = weightedCost α β γ (t * y) (x / y) 1 := by
  let a := 1 - Real.sqrt (1 - t * x)
  let b := 1 - Real.sqrt (1 - t * y)
  have hy₀ := hx.trans hxy
  have hty : t * y ≤ t := mul_le_of_le_one_right ht.1.le hy
  have hty₁ := hty.trans ht.2
  have htx := mul_lt_mul_of_pos_left hxy ht.1
  have ha₀ : 0 < a := sub_pos.mpr <| (Real.sqrt_lt' zero_lt_one).2 (by
    linarith only [mul_pos ht.1 hx])
  have hab : a < b := sub_lt_sub_left
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hty₁) (sub_lt_sub_left htx 1)) 1
  have hb₁ : b ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have ha' : physicalDepth a = t * x := by
    unfold physicalDepth a
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr (htx.le.trans hty₁))]
  have hb' : physicalDepth b = t * y := by
    unfold physicalDepth b
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hty₁)]
  have h₁ := weightedCost_eq_transformed hα hβ hγ ht ha₀ hab hb₁ (hb'.trans_le hty)
  have h₂ := weightedCost_eq_transformed hα hβ hγ ⟨mul_pos ht.1 hy₀, hty₁⟩
    ha₀ hab hb₁ hb'.le
  rw [ha', hb', mul_div_cancel_left₀ _ ht.1.ne', mul_div_cancel_left₀ _ ht.1.ne'] at h₁
  have hdiv : (t * x) / (t * y) = x / y := by field_simp [ht.1.ne',hy₀.ne']
  rw [ha', hb', div_self (mul_pos ht.1 hy₀).ne', hdiv] at h₂
  rw [h₁, h₂]
  ring

private theorem sharpGainLegalDesign {q γ t x y p₁ p₂ : ℝ}
    (hq : 0 < q) (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1) (hz : (x, y) ∈ legalRatios)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂) :
    8 * q * (p₂ - p₁) <
      weightedCost (q * p₁) (q * (1 - p₁)) γ t x y -
      weightedCost (q * p₂) (q * (1 - p₂)) γ t x y := by
  obtain ⟨hx,hxy,hy⟩ := hz
  dsimp only at hx hxy hy
  have hy₀ := hx.trans hxy
  have ht' : t * y ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos ht.1 hy₀, (mul_le_of_le_one_right ht.1.le hy).trans ht.2⟩
  have hx' : x / y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx hy₀, (div_lt_one hy₀).2 hxy⟩
  have hf : 0 < q * (p₂ - p₁) := mul_pos hq (sub_pos.mpr hp)
  have hg := endpoint_sub ht' hp₁ hp₂ hq.le hγ.le hx'
  have hdiff (p : ℝ) (h : p ∈ Icc (0 : ℝ) 1) :
      y ^ 3 * weightedCost (q*p) (q*(1-p)) γ t x y = endpoint γ q (t*y) p (x/y) :=
    geometry_resize (mul_nonneg hq.le h.1) (mul_nonneg hq.le (sub_nonneg.mpr h.2))
      hγ.le ht hx hxy hy
  have hfactor : 8 * (q * (p₂ - p₁)) < q * (p₂ - p₁) * discount (t*y) (x/y) := by
    rw [mul_comm 8]
    exact mul_lt_mul_of_pos_left (sharpGainEndpointBound ht' hx') hf
  have hnorm : y ^ 3 * (8 * q * (p₂ - p₁)) ≤ 8 * (q * (p₂ - p₁)) := by
    rw [mul_assoc 8]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hy₀.le hy)
  refine (mul_lt_mul_iff_of_pos_left (pow_pos hy₀ 3)).mp (hnorm.trans_lt ?_)
  rw [mul_sub (y ^ 3), hdiff p₁ hp₁, hdiff p₂ hp₂, hg]
  exact hfactor


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion
  (weighted_tolerance_expansion)

private theorem sharpGainOptimizerBounds {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 32))
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun z => weightedCost (η^3) 0 1 (η^2) z.1 z.2) legalRatios z) :
    z.2 = 1 ∧ η / 2 ≤ z.1 ∧ z.1 ≤ 3 * η := by
  let t := η ^ 2
  have hη1 : η ≤ 1 := hη.2.trans (by norm_num)
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hη.1 2, pow_le_one₀ hη.1.le hη1⟩
  have hp : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hm' : IsMinOn (fun z => weightedCost (1*η^3*1) (1*η^3*(1-1)) 1 t z.1 z.2)
      legalRatios z := by simpa only [t, one_mul, mul_one, sub_self, mul_zero] using hm
  have he := weighted_tolerance_expansion zero_lt_one hη.1 hη.2 ht hp z hz hm'
  let r := (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)
  let k := r ^ 2 * ((1 - (1 + (1 : ℝ)) * t / 4) - 4) / 6
  have hrden : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hrsqrt : Real.sqrt (1 - t) ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).2 (by linarith only [ht.1])
  have hbase₁ : 1 ≤ 4 / (1 + Real.sqrt (1 - t)) := (le_div_iff₀ hrden).2 (by linarith)
  have hbase₂ : 4 / (1 + Real.sqrt (1 - t)) ≤ (2 : ℝ) ^ (3 : ℝ) := by
    rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    apply (div_le_iff₀ hrden).2
    linarith [Real.sqrt_nonneg (1 - t)]
  have hr₁ : 1 ≤ r := Real.one_le_rpow hbase₁ (by norm_num)
  have hr₂ : r ≤ 2 := by
    have hh := Real.rpow_le_rpow (by positivity) hbase₂ (by norm_num : 0 ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at hh
  have hk' : k = -(r^2 * (3 + t/2)) / 6 := by unfold k; ring
  have ht₄ : 0 ≤ 3 + t/2 := by linarith only [ht.1]
  have ht₅ : 3 + t/2 ≤ 4 := by linarith only [ht.2]
  have hrpow := pow_le_pow_left₀ (zero_le_one.trans hr₁) hr₂ 2
  have hklo : -3 ≤ k := by
    have hb := mul_le_mul hrpow ht₅ ht₄ (by norm_num)
    rw [hk']
    linarith only [hb]
  have hkhi : k ≤ 0 := by
    rw [hk']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg r) ht₄))
      (by norm_num)
  have hrem : |z.1 - r * η - k * η ^ 2| ≤ 182 * η ^ 3 := he.2.1
  obtain ⟨hh₁,hh₂⟩ := abs_le.mp hrem
  have hη₂' : η ^ 2 ≤ (1 / 32) * η := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hη.2 hη.1.le
  have hη₃' : η ^ 3 ≤ (1 / 32) ^ 2 * η := by
    simpa only [pow_succ] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.1.le hη.2 2) hη.1.le
  have hlow₁ := mul_le_mul_of_nonneg_right hr₁ hη.1.le
  have hlow₂ := mul_le_mul_of_nonneg_right hklo (sq_nonneg η)
  have hupp₁ := mul_le_mul_of_nonneg_right hr₂ hη.1.le
  have hupp₂ := mul_nonpos_of_nonpos_of_nonneg hkhi (sq_nonneg η)
  exact ⟨he.1, by linarith only [hh₁, hlow₁, hlow₂, hη₂', hη₃', hη.1],
    by linarith only [hh₂, hupp₁, hupp₂, hη₃', hη.1]⟩

private theorem sharpGainDiscountUpper {η x : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 32))
    (hx₁ : η / 2 ≤ x) (hx₂ : x ≤ 3 * η) : discount (η ^ 2) x ≤ 8 + 54 * η := by
  have hx : 0 < x := (by linarith only [hη.1] : 0 < η / 2).trans_le hx₁
  have hxhalf : x ≤ 1/2 := by linarith only [hη.2, hx₂]
  have hgap : 0 < 1 - x := by linarith
  have ht : η ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos hη.1 2, pow_le_one₀ hη.1.le (hη.2.trans (by norm_num))⟩
  have ho : 0 ≤ outer (η ^ 2) := by unfold outer; positivity
  have ho₁ : outer (η ^ 2) ≤ 1 := by
    have hs : Real.sqrt (1 - η ^ 2) ≤ 1 :=
      (Real.sqrt_le_left zero_le_one).2 (by linarith only [ht.1])
    unfold outer
    linarith
  have ha₁ : anchor (η ^ 2) ≤ 1 := by
    unfold anchor
    linarith only [ho₁, ht.1]
  have hfrac : η^2 / (4*x) ≤ η/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*x)).2
    have hmul := mul_le_mul_of_nonneg_left hx₁ hη.1.le
    linarith only [hmul]
  have hinv : 1 / (1 - x) ≤ 1 + 2*x := by
    apply (div_le_iff₀ hgap).2
    nlinarith only [mul_nonneg hx.le (show 0 ≤ 1 - 2*x by linarith only [hxhalf])]
  have hfrac₂ : outer (η^2) / (1 - x) ≤ 1 + 2*x :=
    (div_le_div_of_nonneg_right ho₁ hgap.le).trans hinv
  have hinner : 0 ≤ η^2 / (4*x) + outer (η^2) / (1 - x) := by positivity
  have hcoef : 8 - 2 * η^2 ≤ 8 := by linarith only [ht.1]
  have hfirst := mul_le_mul_of_nonneg_right hcoef hinner
  have hsecond := mul_le_mul_of_nonneg_left ha₁ (by positivity : 0 ≤ 2 * η^2)
  have hηpow : η^2 ≤ η := by
    convert mul_le_of_le_one_right hη.1.le (hη.2.trans (by norm_num : (1:ℝ) / 32 ≤ 1)) using 1
    ring
  unfold discount
  linarith only [hfirst, hsecond, hfrac, hfrac₂, hηpow, hx₂]


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weighted_outer_endpoint_criterion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
  (weighted_zero_inner_transition)

private noncomputable def qCost (q γ t p : ℝ) (z : ℝ × ℝ) : ℝ :=
  weightedCost (q * p) (q * (1 - p)) γ t z.1 z.2

private theorem sharpGainOptimalBound {q γ t p₁ p₂ : ℝ}
    (hq : 0 < q) (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ legalRatios)
    (hm₂ : IsMinOn (qCost q γ t p₂) legalRatios z₂) :
    8 * q * (p₂ - p₁) < qCost q γ t p₁ z₁ - qCost q γ t p₂ z₂ :=
  (sharpGainLegalDesign hq hγ ht hz₁ hp₁ hp₂ hp).trans_le (sub_le_sub_left (hm₂ hz₁) _)

private theorem sharpGainApproached {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 32)) :
    ∃ z₁ ∈ legalRatios, ∃ z₂ ∈ legalRatios,
      IsMinOn (qCost (η^3) 1 (η^2) 0) legalRatios z₁ ∧
      IsMinOn (qCost (η^3) 1 (η^2) 1) legalRatios z₂ ∧
      let G := (qCost (η^3) 1 (η^2) 0 z₁ - qCost (η^3) 1 (η^2) 1 z₂) / η^3
      8 < G ∧ G ≤ 8 + 54*η := by
  let q := η^3
  let t := η^2
  have hη₁ : η ≤ 1 := hη.2.trans (by norm_num)
  have hq : 0 < q := pow_pos hη.1 3
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hη.1 2, pow_le_one₀ hη.1.le hη₁⟩
  have hp₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hp₁ : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨z₁,hz₁,hm₁⟩ := (weighted_outer_endpoint_criterion (α := 0) (γ := 1)
    le_rfl hq zero_le_one).1 t ht
  obtain ⟨_,_,_,_,hpos,_⟩ := weighted_zero_inner_transition hq zero_lt_one
  obtain ⟨z₂,⟨hz₂,hm₂⟩,_⟩ := hpos t ht
  have hm₁' : IsMinOn (qCost q 1 t 0) legalRatios z₁ := by
    unfold qCost
    simpa only [mul_zero, sub_zero, mul_one] using hm₁
  have hm₂' : IsMinOn (qCost q 1 t 1) legalRatios z₂ := by
    unfold qCost
    simpa only [mul_one, sub_self, mul_zero] using hm₂
  refine ⟨z₁,hz₁,z₂,hz₂,hm₁',hm₂',?_⟩
  dsimp only
  have hlo := sharpGainOptimalBound hq zero_lt_one ht hp₀ hp₁ zero_lt_one hz₁ hm₂'
  refine ⟨(lt_div_iff₀ hq).2 (by simpa only [sub_zero, mul_one] using hlo), ?_⟩
  obtain ⟨hy,hx₁,hx₂⟩ := sharpGainOptimizerBounds hη hz₂ hm₂
  have hx : z₂.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz₂.1,hz₂.2.1.trans_le hz₂.2.2⟩
  have hdiag := endpoint_sub ht hp₀ hp₁ hq.le zero_le_one hx
  have hcost : qCost q 1 t 0 z₂ - qCost q 1 t 1 z₂ = q * discount t z₂.1 := by
    change weightedCost (q * 0) (q * (1 - 0)) 1 t z₂.1 z₂.2 -
      weightedCost (q * 1) (q * (1 - 1)) 1 t z₂.1 z₂.2 = _
    rw [hy]
    change endpoint 1 q t 0 z₂.1 - endpoint 1 q t 1 z₂.1 = _
    simpa only [sub_zero,mul_one] using hdiag
  have hcost' := sub_le_sub_right (hm₁' hz₂) (qCost q 1 t 1 z₂)
  have hbound := (div_le_iff₀ hq).2
    (hcost'.trans_eq hcost |>.trans (mul_comm q _).le)
  exact hbound.trans (sharpGainDiscountUpper hη hx₁ hx₂)


private theorem fixedTotalAttains {q γ t p : ℝ}
    (hq : 0 < q) (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ legalRatios, IsMinOn (qCost q γ t p) legalRatios z := by
  rcases hp.2.lt_or_eq with hp' | rfl
  · exact (weighted_outer_endpoint_criterion (mul_nonneg hq.le hp.1)
      (mul_pos hq (sub_pos.mpr hp')) hγ.le).1 t ht
  · obtain ⟨_,_,_,_,hex,_⟩ := weighted_zero_inner_transition hq hγ
    obtain ⟨z,⟨hz,hm⟩,_⟩ := hex t ht
    refine ⟨z,hz,?_⟩
    unfold qCost
    simpa only [mul_one,sub_self,mul_zero] using hm


/-- Increasing the anchor share has a sharp uniform gain for the attained weighted inverse cost.
The gain bound holds even if the design at the smaller share is not optimal. -/
theorem weighted_anchor_share_gain_sharp {q γ t : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    let cost := fun a : ℝ × (ℝ × ℝ) =>
      weightedCost (q * a.1) (q * (1 - a.1)) γ t a.2.1 a.2.2
    (∀ p ∈ Icc (0 : ℝ) 1, ∃ z ∈ legalRatios,
      IsMinOn (fun z => cost (p, z)) legalRatios z) ∧
    (∀ {p₁ p₂ : ℝ}, p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
      ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios →
        IsMinOn (fun z => cost (p₂, z)) legalRatios z₂ →
        8 * q * (p₂ - p₁) < cost (p₁, z₁) - cost (p₂, z₂)) ∧
    ∀ η ∈ Ioc (0 : ℝ) (1 / 32), q = η ^ 3 → γ = 1 → t = η ^ 2 →
      ∃ z₁ ∈ legalRatios, ∃ z₂ ∈ legalRatios,
        IsMinOn (fun z => cost (0, z)) legalRatios z₁ ∧
        IsMinOn (fun z => cost (1, z)) legalRatios z₂ ∧
        let gain := (cost (0, z₁) - cost (1, z₂)) / q
        8 < gain ∧ gain ≤ 8 + 54 * η := by
  refine ⟨fun _ hp => fixedTotalAttains hq hγ ht hp,
    fun {_ _} hp₁ hp₂ hp {_ _} hz₁ hm₂ => sharpGainOptimalBound hq hγ ht hp₁ hp₂ hp hz₁ hm₂, ?_⟩
  intro η hη hq' hγ' ht'
  subst q γ t
  exact sharpGainApproached hη

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
