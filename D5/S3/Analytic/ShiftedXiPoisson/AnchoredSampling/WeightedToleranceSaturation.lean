/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: The anchor-share crossover reaches scale one at an exact tolerance. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
import Mathlib.Analysis.Convex.Deriv

/-! The weighted optimum has a single share crossover up to an exact saturation tolerance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (profile profileDeriv reciprocal reciprocalDeriv anchor outer endpoint endpointDeriv
    endpoint_deriv discount discountDeriv discount_pos
    endpoint_sub endpoint_deriv_sub critical sign_discount allocationCost minimizing_derivative_zero
    s bracket threshold scaledThreshold scaledThreshold_continuousAt scaleFromCritical
    criticalParameter critical_parameter scale_order)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weightedCost weighted_outer_endpoint_criterion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
  (weighted_zero_inner_transition)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (depthTriangle physicalDepth transformedCost transformedCost_strictConvex_of_positive
    weightedCost_eq_transformed)

private noncomputable def depth (t x : ℝ) : ℝ := 1 - Real.sqrt (1 - t * x)

private theorem depth_lt {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hxy : x < y)
    (hy : y ≤ 1) : depth t x < depth t y := by
  have htx := mul_lt_mul_of_pos_left hxy ht.1
  have hty : t * y ≤ 1 := (mul_le_mul_of_nonneg_left hy ht.1.le).trans (by simpa using ht.2)
  have hs := Real.sqrt_lt_sqrt (sub_nonneg.mpr hty) (sub_lt_sub_left htx 1)
  unfold depth
  linarith

private theorem depth_mem {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    depth t x ∈ Ioo 0 (depth t 1) := by
  refine ⟨?_, depth_lt ht hx.2 le_rfl⟩
  simpa [depth] using depth_lt ht hx.1 hx.2.le

private theorem depth_le_one (t x : ℝ) : depth t x ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

private theorem physical_depth {t x : ℝ} (hx : t * x ≤ 1) :
    physicalDepth (depth t x) = t * x := by
  unfold physicalDepth depth
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hx)]

private theorem ratio_from_depth_legal {t a : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : a ∈ Ioo 0 (depth t 1)) : physicalDepth a / t ∈ Ioo 0 1 := by
  have hb := depth_le_one t 1
  have ha1 := ha.2.trans_le hb
  refine ⟨div_pos (mul_pos ha.1 (show 0 < 2 - a by linarith)) ht.1, ?_⟩
  apply (div_lt_one ht.1).mpr
  have ht' : t * 1 ≤ 1 := by simpa using ht.2
  have hd := physical_depth ht'
  have hgap := mul_pos (sub_pos.mpr ha.2) (show 0 < 2 - a - depth t 1 by linarith [ha.2])
  unfold physicalDepth at hd ⊢
  nlinarith only [hd, hgap]

private noncomputable def transformedSlice (γ q t p a : ℝ) : ℝ :=
  t ^ 3 * transformedCost (q * p) (q * (1 - p)) γ (a, depth t 1)

private theorem transformed_slice_convex {γ q t p : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioo 0 (depth t 1)) (transformedSlice γ q t p) := by
  have hC := transformedCost_strictConvex_of_positive (mul_nonneg hq hp.1)
    (mul_nonneg hq (sub_nonneg.mpr hp.2)) hγ.le (Or.inr (Or.inr hγ))
  refine ⟨convex_Ioo _ _, fun a ha b hb hne k l hk hl hkl => ?_⟩
  have ha' : (a, depth t 1) ∈ depthTriangle 1 := ⟨ha.1, ha.2, depth_le_one _ _⟩
  have hb' : (b, depth t 1) ∈ depthTriangle 1 := ⟨hb.1, hb.2, depth_le_one _ _⟩
  have hneq : (a, depth t 1) ≠ (b, depth t 1) := fun h => hne (congrArg Prod.fst h)
  have h := hC.2 ha' hb' hneq hk hl hkl
  change transformedCost (q * p) (q * (1 - p)) γ
    (k * a + l * b, k * depth t 1 + l * depth t 1) < _ at h
  rw [← add_mul, hkl, one_mul] at h
  unfold transformedSlice
  change t ^ 3 * transformedCost (q * p) (q * (1 - p)) γ (k * a + l * b, depth t 1) < _
  have hm := mul_lt_mul_of_pos_left h (pow_pos ht.1 3)
  change _ < t ^ 3 * (k * transformedCost (q*p) (q*(1-p)) γ (a, depth t 1) +
    l * transformedCost (q*p) (q*(1-p)) γ (b, depth t 1)) at hm
  convert hm using 1
  simp only [smul_eq_mul]
  ring

private theorem transformed_slice_deriv {γ q t p a : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    (ha : a ∈ Ioo 0 (depth t 1)) :
    HasDerivAt (transformedSlice γ q t p)
      (endpointDeriv γ q t p (physicalDepth a / t) * (2 * (1 - a) / t)) a := by
  let x := physicalDepth a / t
  have hx : x ∈ Ioo (0 : ℝ) 1 := ratio_from_depth_legal ht ha
  have hz := hasDerivAt_id a
  have hmap : HasDerivAt (fun a => physicalDepth a / t) (2 * (1 - a) / t) a := by
    convert (hz.mul (hz.const_sub 2)).div_const t using 1
    · rfl
    · simp only [id_eq]
      ring
  have h := (endpoint_deriv ht hp hq hγ hx).comp a hmap
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  have ht' : t * 1 ≤ 1 := by simpa using ht.2
  have hb₁ : physicalDepth (depth t 1) = t := by simpa only [mul_one] using physical_depth ht'
  have hvalue := weightedCost_eq_transformed (mul_nonneg hq hp.1)
    (mul_nonneg hq (sub_nonneg.mpr hp.2)) hγ ht hu.1 hu.2 (depth_le_one _ _) hb₁.le
  rw [hb₁, div_self ht.1.ne'] at hvalue
  exact hvalue.symm

private theorem transformed_derivative_strictMono {γ q t p : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hγ : 0 < γ) :
    StrictMonoOn (deriv (transformedSlice γ q t p)) (Ioo 0 (depth t 1)) :=
  (transformed_slice_convex ht hp hq hγ).strictMonoOn_deriv fun _ ha =>
    (transformed_slice_deriv ht hp hq hγ.le ha).differentiableAt

private theorem transformed_order_from_gradient {γ q t p x y : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q)
    (hγ : 0 < γ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hzero : endpointDeriv γ q t p y = 0) :
    (0 < endpointDeriv γ q t p x ↔ y < x) ∧
    (endpointDeriv γ q t p x = 0 ↔ x = y) ∧
    (endpointDeriv γ q t p x < 0 ↔ x < y) := by
  have hxd := depth_mem ht hx
  have hyd := depth_mem ht hy
  have hr (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) : physicalDepth (depth t w) / t = w := by
    rw [physical_depth ((mul_le_of_le_one_left hw.1.le ht.2).trans hw.2.le)]
    exact mul_div_cancel_left₀ _ ht.1.ne'
  have hder (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) :
      deriv (transformedSlice γ q t p) (depth t w) =
        endpointDeriv γ q t p w * (2 * (1 - depth t w) / t) := by
    have hh := (transformed_slice_deriv ht hp hq hγ.le (depth_mem ht hw)).deriv
    rwa [hr w hw] at hh
  have hval := hder y hy
  rw [hzero, zero_mul] at hval
  have hmul : 0 < 2 * (1 - depth t x) / t :=
    div_pos (mul_pos (by norm_num)
      (sub_pos.mpr (hxd.2.trans_le (depth_le_one _ _)))) ht.1
  have hcomp : StrictMonoOn (fun w => deriv (transformedSlice γ q t p) (depth t w))
      (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    exact transformed_derivative_strictMono ht hp hq hγ (depth_mem ht ha) (depth_mem ht hb)
      (depth_lt ht hab hb.2.le)
  have hpos := (hcomp.lt_iff_lt hy hx)
  have heq := (hcomp.eq_iff_eq hx hy)
  have hneg := (hcomp.lt_iff_lt hx hy)
  rw [hder x hx, hval, mul_pos_iff_of_pos_right hmul] at hpos
  rw [hder x hx, hval, mul_eq_zero, or_iff_left hmul.ne'] at heq
  rw [hder x hx, hval] at hneg
  have hz := (mul_lt_mul_iff_of_pos_right hmul :
    endpointDeriv γ q t p x * _ < 0 * _ ↔ endpointDeriv γ q t p x < 0)
  rw [zero_mul] at hz
  exact ⟨hpos, heq, hz.symm.trans hneg⟩

private theorem allocation_attains_at_outer_endpoint {γ η t p : ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    (∃ z ∈ legalRatios, IsMinOn (allocationCost γ η t p) legalRatios z) ∧
      ∀ z ∈ legalRatios, IsMinOn (allocationCost γ η t p) legalRatios z → z.2 = 1 := by
  let q := γ * η ^ 3
  have hq : 0 < q := mul_pos hγ (pow_pos hη.1 3)
  have hqγ : q ≤ γ := mul_le_of_le_one_right hγ.le (pow_le_one₀ hη.1.le hη.2)
  rcases hp.2.lt_or_eq with hlt | rfl
  · have hpα : 0 ≤ q * p := mul_nonneg hq.le hp.1
    have hpβ : 0 < q * (1 - p) := mul_pos hq (sub_pos.mpr hlt)
    have hαγ := (mul_le_of_le_one_right hq.le hp.2).trans hqγ
    have h := weighted_outer_endpoint_criterion hpα hpβ hγ.le
    exact ⟨h.1 t ht, fun z hz hm => h.2.1.mpr hαγ t ht z ⟨hz, hm⟩⟩
  · obtain ⟨z₁, _, hone, _, huniq, hcap⟩ := weighted_zero_inner_transition hq hγ
    obtain ⟨z, hz, _⟩ := huniq t ht
    refine ⟨⟨z, hz.1, ?_⟩, fun w hw hmin => ?_⟩
    · unfold allocationCost
      simpa only [q, mul_one, sub_self, mul_zero] using hz.2
    · have hm : IsMinOn (fun a => weightedCost q 0 γ t a.1 a.2) legalRatios w := by
        unfold allocationCost at hmin
        simpa only [q, mul_one, sub_self, mul_zero] using hmin
      have h := hcap t ht w ⟨hw, hm⟩
      rw [hone.mpr hqγ, min_eq_left ht.2] at h
      exact mul_left_cancel₀ ht.1.ne' (h.trans (mul_one _).symm)

private theorem finite_share_comparison {γ η t p₁ p₂ : ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ legalRatios) (hz₂ : z₂ ∈ legalRatios)
    (hm₁ : IsMinOn (allocationCost γ η t p₁) legalRatios z₁)
    (hm₂ : IsMinOn (allocationCost γ η t p₂) legalRatios z₂) :
    allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ ∧
      (z₂.1 < z₁.1 ↔ z₁.1 < critical t) ∧
      (z₂.1 = z₁.1 ↔ z₁.1 = critical t) ∧
      (z₁.1 < z₂.1 ↔ critical t < z₁.1) := by
  let q := γ * η ^ 3
  have hq : 0 < q := mul_pos hγ (pow_pos hη.1 3)
  have hfactor : 0 < q * (p₂ - p₁) := mul_pos hq (sub_pos.mpr hp)
  have hy₁ := (allocation_attains_at_outer_endpoint hγ hη ht hp₁).2 z₁ hz₁ hm₁
  have hy₂ := (allocation_attains_at_outer_endpoint hγ hη ht hp₂).2 z₂ hz₂ hm₂
  have hx : z₁.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz₁.1, hz₁.2.1.trans_le hz₁.2.2⟩
  have hy : z₂.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz₂.1, hz₂.2.1.trans_le hz₂.2.2⟩
  have hval : allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ := by
    refine (hm₂ hz₁).trans_lt ?_
    change weightedCost (q * p₂) (q * (1 - p₂)) γ t z₁.1 z₁.2 <
      weightedCost (q * p₁) (q * (1 - p₁)) γ t z₁.1 z₁.2
    rw [hy₁]
    have h := endpoint_sub ht hp₁ hp₂ hq.le hγ.le hx
    have hpos := mul_pos hfactor (discount_pos ht hx)
    exact sub_pos.mp (h.trans_gt hpos)
  refine ⟨hval, ?_⟩
  have hf₁ := minimizing_derivative_zero hγ hη.1 ht hp₁ hz₁ hy₁ hm₁
  have hf₂ := minimizing_derivative_zero hγ hη.1 ht hp₂ hz₂ hy₂ hm₂
  let f := endpointDeriv γ q t p₂
  have hsub := endpoint_deriv_sub (γ := γ) (q := q) (p₁ := p₁) (p₂ := p₂) (t := t) hx
  change endpointDeriv γ (γ * η ^ 3) t p₁ z₁.1 - f z₁.1 = _ at hsub
  rw [hf₁, zero_sub] at hsub
  have hs := sign_discount ht hx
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
  have order := transformed_order_from_gradient ht hp₂ hq.le hγ hx hy hf₂
  exact ⟨order.1.symm.trans (hnegative.trans hs.1),
    (eq_comm.trans order.2.1.symm).trans (hzero.trans hs.2.1),
    order.2.2.symm.trans (hpositive.trans hs.2.2)⟩

private theorem s_bounds {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (5 / 7)) :
    s v ∈ Icc (3 / 4) 1 := by
  have hv0 := hv.1
  have hv1 := hv.2
  have hgap : 0 ≤ 1 - v := by linarith
  have hpart : 0 ≤ v ^ 3 * (1 - v) := mul_nonneg (pow_nonneg hv0.le 3) hgap
  have hpeak : v ^ 3 * (1 - v) ≤ 27 / 256 := by
    have hm := mul_nonneg (sq_nonneg (v - 3 / 4))
      (show 0 ≤ v ^ 2 + v / 2 + 3 / 16 by positivity)
    nlinarith only [hm]
  unfold s
  exact ⟨(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith),
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)⟩

private theorem s_derivative {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (5 / 7)) :
    HasDerivAt s (-(2 * v ^ 2 * (3 - 4 * v)) / s v) v := by
  have hs := s_bounds hv
  have hs0 : 0 < s v := by linarith [hs.1]
  have hrad : 1 - 4 * v ^ 3 * (1 - v) ≠ 0 := by
    intro h
    unfold s at hs0
    rw [h, Real.sqrt_zero] at hs0
    exact (lt_irrefl (0 : ℝ)) hs0
  let g : ℝ → ℝ := fun x => 1 - 4 * x ^ 3 * (1 - x)
  have hz := hasDerivAt_id v
  have hg := ((hz.pow 3).const_mul 4 |>.mul (hz.const_sub 1)).const_sub 1
  have h := (Real.hasDerivAt_sqrt hrad).comp v hg
  change HasDerivAt s ((1 / (2 * s v)) * (-(4 * (3 * v ^ 2 * 1) * (1 - v) + 4 * v ^ 3 * -1))) v at h
  convert h using 1
  field_simp [hs0.ne']
  ring

private theorem bracket_derivative {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (5 / 7)) :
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

private theorem threshold_has_negative_derivative {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (5 / 7)) :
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
  have hb : 18 ≤ b := by
    have hden : 0 < v ^ 3 * (1 - v) := by positivity
    have hnum := mul_nonneg hv0.le hgap.le
    have hpeak := mul_nonneg (sq_nonneg (v - 3 / 4))
      (show 0 ≤ v ^ 2 + v / 2 + 3 / 16 by positivity)
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hnum, hpeak]
  have hℓ : ℓ ≤ -(7 / 10) := by
    dsimp [ℓ]
    by_cases hsplit : v ≤ 2 / 3
    · have hfirst : 1 / 2 ≤ 1 / (2 - v) := by
        apply (le_div_iff₀ hlarge).mpr
        linarith
      have hsecond : 1 / (1 + v) ≤ 1 := by
        apply (div_le_iff₀ hplus).mpr
        linarith
      have hthird : 9 / 2 ≤ 3 / v := by
        apply (le_div_iff₀ hv0).mpr
        linarith
      have hfourth : 1 / (1 - v) ≤ 3 := by
        apply (div_le_iff₀ hgap).mpr
        linarith
      linarith only [hfirst, hsecond, hthird, hfourth]
    · have hpair : 1 / (1 + v) ≤ 1 / (2 - v) :=
        one_div_le_one_div_of_le hlarge (by linarith)
      have hthird : 21 / 5 ≤ 3 / v := by
        apply (le_div_iff₀ hv0).mpr
        linarith
      have hfourth : 1 / (1 - v) ≤ 7 / 2 := by
        apply (div_le_iff₀ hgap).mpr
        linarith
      linarith only [hpair, hthird, hfourth]
  have hd0 : d ≤ 0 := by
    have hcoef : 0 ≤ 3 - 4 * v := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hroot0.le
  have hfirst : b * ℓ * ((1 + root) / 2) ≤ -(63 / 10) := by
    have hb0 : 0 ≤ b := by linarith
    have hneg : 0 ≤ -ℓ := by linarith
    have hhalf : 1 / 2 ≤ (1 + root) / 2 := by linarith
    have hprod : 18 * (7 / 10 : ℝ) ≤ b * -ℓ :=
      mul_le_mul hb (by linarith) (by norm_num) hb0
    have hbound := mul_le_mul hprod hhalf (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (mul_nonneg hb0 hneg)
    nlinarith only [hbound]
  have hcombine : b / 2 - (1 + v) / root ^ 2 ≥ 0 := by
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3 / 4 by norm_num) hroot.1 2
    have hratio : (1 + v) / root ^ 2 ≤ 4 := by
      apply (div_le_iff₀ (sq_pos_of_pos hroot0)).mpr
      linarith only [hv1, hsq]
    linarith only [hb, hratio]
  have hlast : b * (d / 2) + (1 * root - (1 + v) * d) / root ^ 2 ≤ 4 / 3 := by
    have hinv : 1 / root ≤ 4 / 3 := by
      apply (div_le_iff₀ hroot0).mpr
      exact (by have h : 3 / 4 ≤ root := hroot.1; linarith)
    have hfact : b * (d / 2) + (1 * root - (1 + v) * d) / root ^ 2 =
        1 / root + (b / 2 - (1 + v) / root ^ 2) * d := by
      field_simp [hroot0.ne']
      ring
    rw [hfact]
    linarith only [hinv, mul_nonpos_of_nonneg_of_nonpos hcombine hd0]
  let derivative := b * ℓ * ((1 + root) / 2) + b * (d / 2) + (1 * root - (1 + v) * d) / root ^ 2
  refine ⟨derivative, by dsimp only [derivative]; linarith only [hfirst, hlast], ?_⟩
  have hroot' := s_derivative hv
  have hb' := bracket_derivative hv
  have h := (hb'.mul ((hroot'.const_add 1).div_const 2)).add
    (((hasDerivAt_id v).const_add 1).div hroot' hroot0.ne')
  convert h using 1
  · rfl
  · change b * ℓ * ((1 + root) / 2) + b * (d / 2) + (1 * root - (1 + v) * d) / root ^ 2 = _
    dsimp only [b, root, ℓ, d, id_eq]

private theorem threshold_strictAnti : StrictAntiOn threshold (Ioc 0 (5 / 7)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro v hv
    obtain ⟨_, _, h⟩ := threshold_has_negative_derivative hv
    exact h.continuousAt.continuousWithinAt
  · intro v hv
    obtain ⟨_, hd, h⟩ := threshold_has_negative_derivative (interior_subset hv)
    rwa [h.deriv]

private theorem scaledThreshold_eq {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (5 / 7)) :
    scaledThreshold v = v ^ 3 * threshold v := by
  have hs := (s_bounds hv).1
  have hs0 : 0 < s v := by linarith
  have hgap : 0 < 1 - v := by linarith [hv.2]
  unfold scaledThreshold threshold bracket
  field_simp [hv.1.ne', hgap.ne', hs0.ne']

private theorem critical_coordinate {v : ℝ} (hv : 0 < v) (hv₂ : v ^ 2 ≤ 1 / 2) :
    Real.sqrt (1 - scaleFromCritical v) = 1 - 2 * v ^ 2 ∧
      critical (scaleFromCritical v) = v / (1 + v) := by
  have hn : 0 ≤ 1 - 2 * v ^ 2 := by linarith
  have hs : Real.sqrt (1 - scaleFromCritical v) = 1 - 2 * v ^ 2 := by
    rw [show 1 - scaleFromCritical v = (1 - 2 * v ^ 2) ^ 2 by unfold scaleFromCritical; ring]
    exact Real.sqrt_sq hn
  refine ⟨hs, ?_⟩
  unfold critical
  rw [hs, show (1 - (1 - 2 * v ^ 2)) / 2 = v ^ 2 by ring, Real.sqrt_sq hv.le]

private theorem critical_derivative_formula {γ η v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (5 / 7))
    (hv₂ : v ^ 2 ≤ 1 / 2) :
    let t := scaleFromCritical v
    let x := critical t
    endpointDeriv γ (γ * η ^ 3) t 0 x =
      (8 - 2 * t) * γ * (1 - v ^ 2) / (1 - x) ^ 2 * (1 - η ^ 3 * threshold v) := by
  dsimp only
  let t := scaleFromCritical v
  let x := critical t
  have hcoord := critical_coordinate hv.1 hv₂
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

private noncomputable def upperParameter : ℝ := Real.sqrt (1 / 2)

private theorem upperParameter_mem : upperParameter ∈ Ioc (0 : ℝ) (5 / 7) := by
  unfold upperParameter
  exact ⟨Real.sqrt_pos.2 (by norm_num), (Real.sqrt_le_left (by norm_num)).2 (by norm_num)⟩

private theorem upperParameter_sq : upperParameter ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private theorem criticalParameter_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    criticalParameter t ∈ Ioc 0 upperParameter := by
  have h := critical_parameter ht
  exact ⟨h.1, (Real.le_sqrt h.1.le (by norm_num)).2 h.2.1⟩

private theorem critical_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    critical t ∈ Ioo (0 : ℝ) 1 := by
  have hv := (criticalParameter_mem ht).1
  have hd : 0 < 1 + criticalParameter t := by positivity
  change criticalParameter t / (1 + criticalParameter t) ∈ Ioo 0 1
  exact ⟨div_pos hv hd, (div_lt_one hd).2 (by linarith)⟩

private theorem phase_order {γ η t p₁ p₂ : ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ legalRatios) (hz₂ : z₂ ∈ legalRatios)
    (hm₁ : IsMinOn (allocationCost γ η t p₁) legalRatios z₁)
    (hm₂ : IsMinOn (allocationCost γ η t p₂) legalRatios z₂) :
    let m := η ^ 3 * threshold (criticalParameter t)
    allocationCost γ η t p₂ z₂ < allocationCost γ η t p₁ z₁ ∧
      (z₂.1 < z₁.1 ↔ m < 1) ∧ (z₂.1 = z₁.1 ↔ m = 1) ∧ (z₁.1 < z₂.1 ↔ 1 < m) := by
  dsimp only
  obtain ⟨hval, hlt, heq, hgt⟩ := finite_share_comparison hγ hη ht hp₁ hp₂ hp hz₁ hz₂ hm₁ hm₂
  let q := γ * η ^ 3
  have hq : 0 ≤ q := mul_nonneg hγ.le (pow_nonneg hη.1.le 3)
  have hc := critical_mem ht
  have hx : z₁.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz₁.1, hz₁.2.1.trans_le hz₁.2.2⟩
  have hy := (allocation_attains_at_outer_endpoint hγ hη ht hp₁).2 z₁ hz₁ hm₁
  have hz := minimizing_derivative_zero hγ hη.1 ht hp₁ hz₁ hy hm₁
  obtain ⟨hpos, hzero, hneg⟩ := transformed_order_from_gradient ht hp₁ hq hγ hc hx hz
  have hd := endpoint_deriv_sub (γ := γ) (q := q) (t := t) (p₁ := 0) (p₂ := p₁) hc
  rw [(sign_discount ht hc).2.1.mpr rfl, mul_zero, sub_eq_zero] at hd
  let v := criticalParameter t
  have hv := criticalParameter_mem ht
  have hparam := critical_parameter ht
  have hv' : v ∈ Ioc (0 : ℝ) (5 / 7) := ⟨hv.1, hv.2.trans upperParameter_mem.2⟩
  have hformula := critical_derivative_formula (γ := γ) (η := η) hv' hparam.2.1
  dsimp only at hformula
  rw [← hparam.2.2.1, hd] at hformula
  have hfactor : 0 < (8 - 2 * t) * γ * (1 - v ^ 2) / (1 - critical t) ^ 2 := by
    have ha : 0 < 8 - 2 * t := by linarith [ht.2]
    have hb : 0 < 1 - v ^ 2 := by linarith only [hparam.2.1]
    have hg := sub_pos.mpr hc.2
    positivity
  rw [hformula, mul_pos_iff_of_pos_left hfactor, sub_pos] at hpos
  rw [hformula, mul_eq_zero, or_iff_right hfactor.ne', sub_eq_zero] at hzero
  rw [hformula] at hneg
  have hh := mul_lt_mul_iff_of_pos_left hfactor
    (b := 1 - η ^ 3 * threshold v) (c := 0)
  rw [mul_zero, sub_neg] at hh
  exact ⟨hval, hlt.trans hpos.symm, heq.trans (eq_comm.trans (hzero.symm.trans eq_comm)),
    hgt.trans (hneg.symm.trans hh)⟩

private theorem scaleFromCritical_upper : scaleFromCritical upperParameter = 1 := by
  unfold scaleFromCritical
  rw [upperParameter_sq]
  norm_num

private theorem scaleFromCritical_mem {v : ℝ} (hv : v ∈ Ioc 0 upperParameter) :
    scaleFromCritical v ∈ Ioc (0 : ℝ) 1 := by
  have hv₂ := (pow_le_pow_left₀ hv.1.le hv.2 2).trans_eq upperParameter_sq
  constructor
  · unfold scaleFromCritical
    have hg : 0 < 1 - v ^ 2 := by linarith
    have := hv.1
    positivity
  · unfold scaleFromCritical
    nlinarith only [sq_nonneg (1 - 2 * v ^ 2)]

private theorem threshold_strictAntiOn_upper : StrictAntiOn threshold (Ioc 0 upperParameter) :=
  threshold_strictAnti.mono fun _ hu => ⟨hu.1, hu.2.trans upperParameter_mem.2⟩

private theorem threshold_upper_gt_one : 1 < threshold upperParameter := by
  let v := upperParameter
  have hv := upperParameter_mem
  have hv₂ : v ^ 2 = 1 / 2 := upperParameter_sq
  have hgap : 0 < 1 - v := by linarith [hv.2]
  obtain ⟨hslo, hshi⟩ := s_bounds hv
  have hs : 0 < s v := by linarith
  have hfirst : 0 ≤ bracket v * ((1 + s v) / 2) := by
    have h₂ : 0 < 2 - v := by linarith [hv.2]
    have := hv.1
    unfold bracket
    positivity
  have hlast : 1 < (1 + v) / s v := (lt_div_iff₀ hs).2 (by linarith [hv.1])
  exact hlast.trans_le (le_add_of_nonneg_left hfirst)

/-- Normalized total tolerance at which the tie reaches sampling scale one. -/
noncomputable def anchorShareSaturationTolerance : ℝ := (threshold upperParameter)⁻¹ ^ ((1 : ℝ) / 3)

private theorem cutoff_mem : anchorShareSaturationTolerance ∈ Ioo (0 : ℝ) 1 := by
  have hk := threshold_upper_gt_one
  have hpos : 0 < threshold upperParameter := zero_lt_one.trans hk
  refine ⟨Real.rpow_pos_of_pos (inv_pos.mpr hpos) _, ?_⟩
  exact Real.rpow_lt_one (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ hk) (by norm_num)

private theorem cutoff_mul_threshold :
    anchorShareSaturationTolerance ^ 3 * threshold upperParameter = 1 := by
  have hk : 0 < threshold upperParameter := zero_lt_one.trans threshold_upper_gt_one
  have h : anchorShareSaturationTolerance ^ 3 = (threshold upperParameter)⁻¹ := by
    unfold anchorShareSaturationTolerance
    simpa using Real.rpow_inv_natCast_pow (inv_nonneg.mpr hk.le) (show (3 : ℕ) ≠ 0 by decide)
  rw [h, inv_mul_cancel₀ hk.ne']

private theorem exists_threshold {η : ℝ} (hη : 0 < η) (hηw : η ≤ anchorShareSaturationTolerance) :
    ∃ v ∈ Ioc 0 upperParameter, η ^ 3 * threshold v = 1 := by
  let f : ℝ → ℝ := fun v => v ^ 3 - η ^ 3 * scaledThreshold v
  have hc : ContinuousOn f (Icc 0 upperParameter) := by
    intro v hv
    have hs : 0 < s v := by
      rcases hv.1.lt_or_eq with hv0 | hv0
      · have := (s_bounds ⟨hv0, hv.2.trans upperParameter_mem.2⟩).1
        linarith
      · subst v
        norm_num [s]
    have hgap : 0 < 1 - v := by linarith [hv.2.trans upperParameter_mem.2]
    exact ((continuousAt_id.pow 3).sub (continuousAt_const.mul
      (scaledThreshold_continuousAt hs.ne' hgap.ne'))).continuousWithinAt
  have hzero : f 0 < 0 := by
    dsimp [f, scaledThreshold, s]
    norm_num
    positivity
  have hw0 := upperParameter_mem.1
  have hk : 0 < threshold upperParameter := zero_lt_one.trans threshold_upper_gt_one
  have hprod := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hηw 3) hk.le
  rw [cutoff_mul_threshold] at hprod
  have hw : 0 ≤ f upperParameter := by
    have h := mul_nonneg (pow_nonneg hw0.le 3) (sub_nonneg.mpr hprod)
    dsimp [f]
    rw [scaledThreshold_eq upperParameter_mem]
    linarith only [show
      upperParameter ^ 3 - η ^ 3 * (upperParameter ^ 3 * threshold upperParameter) =
      upperParameter ^ 3 * (1 - η ^ 3 * threshold upperParameter) by ring, h]
  obtain ⟨v, hv, hf⟩ := intermediate_value_Icc hw0.le hc
    (show (0 : ℝ) ∈ Icc (f 0) (f upperParameter) from ⟨hzero.le, hw⟩)
  have hv' : v ∈ Ioc 0 upperParameter := ⟨lt_of_le_of_ne hv.1 (by
    intro heq
    subst v
    exact hzero.ne hf), hv.2⟩
  refine ⟨v, hv', mul_left_cancel₀ (pow_pos hv'.1 3).ne' ?_⟩
  dsimp [f] at hf
  rw [scaledThreshold_eq ⟨hv'.1, hv'.2.trans upperParameter_mem.2⟩] at hf
  calc
    v ^ 3 * (η ^ 3 * threshold v) = η ^ 3 * (v ^ 3 * threshold v) := by ring
    _ = v ^ 3 * 1 := by linarith only [hf]

private theorem threshold_scale_orders {η t v : ℝ} (hη : 0 < η)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc 0 upperParameter)
    (heq : η ^ 3 * threshold v = 1) :
    let m := η ^ 3 * threshold (criticalParameter t)
    (m < 1 ↔ scaleFromCritical v < t) ∧
      (m = 1 ↔ t = scaleFromCritical v) ∧ (1 < m ↔ t < scaleFromCritical v) := by
  dsimp only
  let w := criticalParameter t
  have hw := criticalParameter_mem ht
  have ⟨_, hw₂, hscale, _⟩ := critical_parameter ht
  have hv₂ := (pow_le_pow_left₀ hv.1.le hv.2 2).trans_eq upperParameter_sq
  have hp := pow_pos hη 3
  have hmono : StrictAntiOn threshold (Ioc 0 upperParameter) := threshold_strictAntiOn_upper
  have forward : scaleFromCritical v < t ↔ v < w := by
    rw [hscale]
    exact scale_order hv.1 hw.1 hv₂ hw₂
  have backward : t < scaleFromCritical v ↔ w < v := by
    rw [hscale]
    exact scale_order hw.1 hv.1 hw₂ hv₂
  have same : t = scaleFromCritical v ↔ w = v := by
    refine ⟨fun h => le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_), fun h => ?_⟩
    · intro hvw
      exact (forward.mpr hvw).ne' h
    · intro hwv
      exact (backward.mpr hwv).ne h
    · exact hscale.trans (congrArg scaleFromCritical h)
  rw [← heq, mul_lt_mul_iff_of_pos_left hp, mul_right_inj' hp.ne',
    mul_lt_mul_iff_of_pos_left hp]
  exact ⟨(hmono.lt_iff_gt hw hv).trans forward.symm,
    (hmono.injOn.eq_iff hw hv).trans same.symm,
    (hmono.lt_iff_gt hv hw).trans backward.symm⟩

private theorem cutoff_orders {η : ℝ} (hη : 0 < η) :
    (η ^ 3 * threshold upperParameter < 1 ↔ η < anchorShareSaturationTolerance) ∧
    (η ^ 3 * threshold upperParameter = 1 ↔ η = anchorShareSaturationTolerance) ∧
    (1 < η ^ 3 * threshold upperParameter ↔ anchorShareSaturationTolerance < η) := by
  have hk : 0 < threshold upperParameter := zero_lt_one.trans threshold_upper_gt_one
  rw [← cutoff_mul_threshold,
    mul_lt_mul_iff_of_pos_right hk, mul_left_inj' hk.ne', mul_lt_mul_iff_of_pos_right hk]
  have hpow : StrictMonoOn (fun a : ℝ => a ^ (3 : ℕ)) (Ici 0) :=
    fun _ ha _ _ hab => pow_lt_pow_left₀ hab ha (by decide)
  exact ⟨hpow.lt_iff_lt hη.le cutoff_mem.1.le, hpow.eq_iff_eq hη.le cutoff_mem.1.le,
    hpow.lt_iff_lt cutoff_mem.1.le hη.le⟩

private theorem subcritical_scale_lt_one {η v : ℝ} (hη : 0 < η)
    (hv : v ∈ Ioc 0 upperParameter) (heq : η ^ 3 * threshold v = 1) :
    scaleFromCritical v < 1 ↔ η < anchorShareSaturationTolerance := by
  rw [← scaleFromCritical_upper, scale_order hv.1 upperParameter_mem.1
    ((pow_le_pow_left₀ hv.1.le hv.2 2).trans_eq upperParameter_sq) upperParameter_sq.le,
    ← (threshold_strictAntiOn_upper.lt_iff_gt (show upperParameter ∈ Ioc 0 upperParameter from
      ⟨upperParameter_mem.1, le_rfl⟩) hv), ← mul_lt_mul_iff_of_pos_left (pow_pos hη 3), heq]
  exact (cutoff_orders hη).1

/-- Increasing the anchor share lowers the attained cost. The inner-ratio crossover reaches
scale one at the saturation tolerance and is absent above it. -/
theorem weighted_anchor_share_saturation :
    anchorShareSaturationTolerance ∈ Ioo (0 : ℝ) 1 ∧
    ∀ η ∈ Ioc (0 : ℝ) 1, ∃ T ∈ Ioc (0 : ℝ) 1, (T < 1 ↔ η < anchorShareSaturationTolerance) ∧
      ∀ {γ t : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
        let cost := fun a : ℝ × (ℝ × ℝ) =>
          weightedCost (γ * η ^ 3 * a.1) (γ * η ^ 3 * (1 - a.1)) γ t a.2.1 a.2.2
        (∀ p ∈ Icc (0 : ℝ) 1, ∃ z ∈ legalRatios,
          IsMinOn (fun z => cost (p, z)) legalRatios z) ∧
        ∀ {p₁ p₂ : ℝ}, p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
          ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
            IsMinOn (fun z => cost (p₁, z)) legalRatios z₁ →
            IsMinOn (fun z => cost (p₂, z)) legalRatios z₂ →
            cost (p₂, z₂) < cost (p₁, z₁) ∧
              (z₂.1 < z₁.1 ↔ T < t) ∧
              (z₂.1 = z₁.1 ↔ η ≤ anchorShareSaturationTolerance ∧ t = T) ∧
              (z₁.1 < z₂.1 ↔ t < T ∨ anchorShareSaturationTolerance < η) := by
  refine ⟨cutoff_mem, fun η hη => ?_⟩
  by_cases hηw : η ≤ anchorShareSaturationTolerance
  · obtain ⟨v, hv, heq⟩ := exists_threshold hη.1 hηw
    refine ⟨scaleFromCritical v, scaleFromCritical_mem hv, subcritical_scale_lt_one hη.1 hv heq,
      fun {_ _} hγ ht => ⟨fun _ hp => (allocation_attains_at_outer_endpoint hγ hη ht hp).1, ?_⟩⟩
    intro p₁ p₂ hp₁ hp₂ hp z₁ z₂ hz₁ hz₂ hm₁ hm₂
    have ⟨hval, hlt, hz, hgt⟩ := phase_order hγ hη ht hp₁ hp₂ hp hz₁ hz₂ hm₁ hm₂
    have ⟨hl, he, hh⟩ := threshold_scale_orders hη.1 ht hv heq
    exact ⟨hval, hlt.trans hl, hz.trans (by simpa only [hηw, true_and] using he),
      hgt.trans (by simpa only [not_lt_of_ge hηw, or_false] using hh)⟩
  · have hwη := lt_of_not_ge hηw
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [not_lt_of_ge hwη.le],
      fun {_ _} hγ ht => ⟨fun _ hp => (allocation_attains_at_outer_endpoint hγ hη ht hp).1, ?_⟩⟩
    intro p₁ p₂ hp₁ hp₂ hp z₁ z₂ hz₁ hz₂ hm₁ hm₂
    have ⟨hval, hlt, hz, hgt⟩ := phase_order hγ hη ht hp₁ hp₂ hp hz₁ hz₂ hm₁ hm₂
    have hv := criticalParameter_mem ht
    have hk := threshold_strictAntiOn_upper.antitoneOn hv ⟨upperParameter_mem.1, le_rfl⟩ hv.2
    have hm := ((cutoff_orders hη.1).2.2.mpr hwη).trans_le
      (mul_le_mul_of_nonneg_left hk (pow_nonneg hη.1.le 3))
    exact ⟨hval, by simp [hlt, not_lt_of_ge ht.2, not_lt_of_ge hm.le],
      by simp [hz, hm.ne', hηw], by simp [hgt, hm, hwη]⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
