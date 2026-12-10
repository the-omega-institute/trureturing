/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain]
   utility: none
   digest: The curvature of the attained share cost vanishes exactly at the saturation tie. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! The positive depth Hessian controls the share derivatives of the attained cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped ContDiff Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature

open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedTransition
  (physicalDepth transformedCost transformedCost_strictConvex_of_positive
    weightedCost_eq_transformed)
open WeightedToleranceCrossover
  (allocationCost endpoint endpoint_sub discount threshold criticalParameter)
open WeightedToleranceSaturation (allocation_attains_at_outer_endpoint phase_order)

noncomputable section

private def gap (c a : ℝ) : ℝ := (1 - a) ^ 2 - c ^ 2

private theorem gap_deriv (c a : ℝ) :
    HasDerivAt (gap c) (-2 * (1 - a)) a := by
  convert (((hasDerivAt_id a).const_sub 1).pow 2).sub_const (c ^ 2) using 1
  · rfl
  · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring

private theorem reciprocal_gap_deriv {c a : ℝ} (hgap : gap c a ≠ 0) :
    HasDerivAt (fun x => (gap c x)⁻¹) (2 * (1 - a) / gap c a ^ 2) a := by
  convert (gap_deriv c a).inv hgap using 1
  ring

private theorem reciprocal_gap_second {c a : ℝ} (hgap : gap c a ≠ 0) :
    HasDerivAt (deriv (fun x => (gap c x)⁻¹))
      (2 * (3 * (1 - a) ^ 2 + c ^ 2) / gap c a ^ 3) a := by
  have hnum : HasDerivAt (fun x => 2 * (1 - x)) (-2) a := by
    convert ((hasDerivAt_id a).const_sub 1).const_mul 2 using 1 <;> norm_num
  have hcalc := hnum.div ((gap_deriv c a).pow 2) (pow_ne_zero 2 hgap)
  have heg : ∀ᶠ x in 𝓝 a, gap c x ≠ 0 :=
    (gap_deriv c a).continuousAt.eventually_ne hgap
  have heq : (fun x => 2 * (1 - x) / gap c x ^ 2) =ᶠ[𝓝 a]
      deriv (fun x => (gap c x)⁻¹) := heg.mono fun x hx =>
    (reciprocal_gap_deriv hx).deriv.symm
  convert hcalc.congr_of_eventuallyEq heq.symm using 1
  field_simp [hgap]
  simp [gap]
  ring

private theorem outer_rewrite {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) b) (hb : b ≤ 1) :
    transformedCost 0 0 1 (a,b) =
      (1 + (3 + (1 - b) ^ 2) * (gap (1 - b) a)⁻¹) / (b ^ 2 * (2 - b)) := by
  have hgap : 0 < gap (1 - b) a := by
    unfold gap
    rw [sq_sub_sq]
    exact mul_pos (by linarith [ha.2]) (by linarith [ha.2])
  have h1 : 0 < b := ha.1.trans ha.2
  have h2 : 0 < 2 - b := by linarith
  have h3 : 0 < b - a := sub_pos.mpr ha.2
  have h4 : 0 < 2 - a - b := by linarith [ha.2]
  simp only [transformedCost, zero_mul, zero_add, one_mul]
  field_simp [hgap.ne', h1.ne', h2.ne', h3.ne', h4.ne']
  simp [gap]
  ring

private theorem outer_second_pos {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) b) (hb : b ≤ 1) :
    0 < deriv (deriv (fun x => transformedCost 0 0 1 (x,b))) a := by
  have hgap : 0 < gap (1 - b) a := by
    unfold gap
    rw [sq_sub_sq]
    exact mul_pos (by linarith [ha.2]) (by linarith [ha.2])
  have hb0 : 0 < b := ha.1.trans ha.2
  have hb2 : 0 < 2 - b := by linarith
  have hweight : 0 < (3 + (1-b)^2) / (b^2 * (2-b)) := by positivity
  let f := fun x : ℝ => (gap (1-b) x)⁻¹
  have heq : (fun x => transformedCost 0 0 1 (x,b)) =ᶠ[𝓝 a]
      fun x => 1 / (b^2*(2-b)) + ((3 + (1-b)^2) / (b^2*(2-b))) * f x := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    rw [outer_rewrite hx hb]
    dsimp [f]
    ring
  have hd₁ : deriv (fun x => transformedCost 0 0 1 (x,b)) =ᶠ[𝓝 a]
      fun x => ((3+(1-b)^2)/(b^2*(2-b))) * deriv f x := by
    filter_upwards
      [heq.eventuallyEq_nhds, (gap_deriv (1-b) a).continuousAt.eventually_ne hgap.ne']
      with x hx hg
    exact hx.deriv_eq.trans (((reciprocal_gap_deriv hg).const_mul _).const_add _).deriv |>.trans
      (congrArg (fun z => _ * z) (reciprocal_gap_deriv hg).deriv.symm)
  rw [hd₁.deriv_eq, ((reciprocal_gap_second hgap.ne').const_mul _).deriv]
  have hu : 0 < 1 - a := sub_pos.mpr (ha.2.trans_le hb)
  positivity

private theorem transformed_smooth {α β γ b a : ℝ} (ha : a ∈ Ioo 0 b) (hb : b ≤ 1) :
    ContDiffAt ℝ ω (fun x => transformedCost α β γ (x, b)) a := by
  have ha0 := ha.1
  have hb0 := ha.1.trans ha.2
  have ha2 : 0 < 2 - a := by linarith [ha.2]
  have hb2 : 0 < 2 - b := by linarith
  have hgap := sub_pos.mpr ha.2
  have hedge : 0 < 2 - a - b := by linarith [ha.2]
  unfold transformedCost
  dsimp only
  fun_prop (disch := positivity)

private theorem residual_second_nonneg {α β a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpositive : 0 < α ∨ 0 < β) (ha : a ∈ Ioo 0 b) (hb : b ≤ 1) :
    0 ≤ deriv (deriv (fun x => transformedCost α β 0 (x, b))) a := by
  let f := fun x => transformedCost α β 0 (x, b)
  let j : ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ b)
  have hc := (transformedCost_strictConvex_of_positive hα hβ le_rfl
    (hpositive.imp id Or.inl)).convexOn.comp_affineMap j
  have hcv : ConvexOn ℝ (Ioo 0 b) f :=
    hc.subset (fun _ hx => ⟨hx.1, hx.2, hb⟩) (convex_Ioo _ _)
  have hm := hcv.monotoneOn_deriv fun x hx =>
    (transformed_smooth (a := x) hx hb).differentiableAt (by simp)
  have hn := hm.derivWithin_nonneg (x := a)
  rwa [derivWithin_of_mem_nhds (Ioo_mem_nhds ha.1 ha.2)] at hn

private theorem transformed_second_pos {α β γ a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpositive : 0 < α ∨ 0 < β) (hγ : 0 < γ) (ha : a ∈ Ioo 0 b) (hb : b ≤ 1) :
    0 < deriv (deriv (fun x => transformedCost α β γ (x, b))) a := by
  let f := fun x => transformedCost α β 0 (x, b)
  let g := fun x => transformedCost 0 0 1 (x, b)
  have heq : (fun x => transformedCost α β γ (x, b)) = fun x => f x + γ * g x := by
    funext x
    simp [f, g, transformedCost]
  have hd₁ : deriv (fun x => transformedCost α β γ (x, b)) =ᶠ[𝓝 a]
      fun x => deriv f x + γ * deriv g x := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    have hf : DifferentiableAt ℝ f x :=
      (transformed_smooth hx hb).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ g x :=
      (transformed_smooth hx hb).differentiableAt (by simp)
    rw [heq]
    exact (hf.hasDerivAt.fun_add (hg.hasDerivAt.const_mul γ)).deriv
  have hf : DifferentiableAt ℝ (deriv f) a :=
    ((transformed_smooth ha hb).derivWithin (m := 1) (by simp)).differentiableAt_one
  have hg : DifferentiableAt ℝ (deriv g) a :=
    ((transformed_smooth ha hb).derivWithin (m := 1) (by simp)).differentiableAt_one
  rw [hd₁.deriv_eq, (hf.hasDerivAt.fun_add (hg.hasDerivAt.const_mul γ)).deriv]
  exact add_pos_of_nonneg_of_pos (residual_second_nonneg hα hβ hpositive ha hb)
    (mul_pos hγ (outer_second_pos ha hb))

private def depth (t x : ℝ) : ℝ := 1 - Real.sqrt (1 - t * x)

private theorem cap_le_one (t : ℝ) : depth t 1 ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

private theorem physical_depth {t x : ℝ} (h : t * x ≤ 1) :
    physicalDepth (depth t x) = t * x := by
  unfold physicalDepth depth
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr h)]

private theorem depth_legal {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
    depth t x ∈ Ioo 0 (depth t 1) := by
  have hprod := mul_pos ht.1 hx.1
  have hlt : t * x < t := by simpa using mul_lt_mul_of_pos_left hx.2 ht.1
  have hbase : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [depth, mul_one, mem_Ioo, sub_pos, sub_lt_sub_iff_left]
  refine ⟨?_, Real.sqrt_lt_sqrt hbase (by linarith)⟩
  simpa using Real.sqrt_lt_sqrt (by linarith : 0 ≤ 1 - t * x)
    (show 1 - t * x < 1 by linarith)

private theorem ratio_legal {t a : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 (depth t 1)) : physicalDepth a / t ∈ Ioo 0 1 := by
  have hb := cap_le_one t
  have ha1 := ha.2.trans_le hb
  refine ⟨div_pos (mul_pos ha.1 (show 0 < 2 - a by linarith)) ht.1, ?_⟩
  apply (div_lt_one ht.1).mpr
  have hd : physicalDepth (depth t 1) = t := by
    simpa using physical_depth (t := t) (x := 1) (by simpa using ht.2)
  have hg := mul_pos (sub_pos.mpr ha.2) (show 0 < 2 - a - depth t 1 by linarith [ha.2])
  unfold physicalDepth at hd ⊢
  nlinarith only [hd, hg]

private def shareCost (γ q t p a : ℝ) : ℝ :=
  t ^ 3 * transformedCost (q * p) (q * (1 - p)) γ (a, depth t 1)

private theorem shareCost_eq_endpoint {γ q t p a : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (ha : a ∈ Ioo 0 (depth t 1)) :
    shareCost γ q t p a = endpoint γ q t p (physicalDepth a / t) := by
  have hcap : physicalDepth (depth t 1) = t := by
    simpa using physical_depth (t := t) (x := 1) (by simpa using ht.2)
  have he := weightedCost_eq_transformed (mul_nonneg hq hp.1)
    (mul_nonneg hq (sub_nonneg.mpr hp.2)) hγ ht ha.1 ha.2 (cap_le_one t) hcap.le
  rwa [hcap, div_self ht.1.ne', eq_comm] at he

private theorem shareCost_smooth {γ q t p a : ℝ} (ha : a ∈ Ioo 0 (depth t 1)) :
    ContDiffAt ℝ ω (shareCost γ q t p) a :=
  contDiffAt_const.mul (transformed_smooth ha (cap_le_one t))

private theorem shareCost_second_pos {γ q t p a : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (ha : a ∈ Ioo 0 (depth t 1)) :
    0 < deriv (deriv (shareCost γ q t p)) a := by
  let f := fun x => transformedCost (q * p) (q * (1 - p)) γ (x, depth t 1)
  have he : deriv (shareCost γ q t p) =ᶠ[𝓝 a] fun x => t ^ 3 * deriv f x := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    exact ((transformed_smooth hx (cap_le_one t) :
      ContDiffAt ℝ ω f x).differentiableAt (by simp)).hasDerivAt.const_mul _ |>.deriv
  have hd := (((transformed_smooth ha (cap_le_one t) :
    ContDiffAt ℝ ω f a).derivWithin (m := 1) (by simp)).differentiableAt_one).hasDerivAt
  rw [he.deriv_eq, (hd.const_mul _).deriv]
  refine mul_pos (pow_pos ht.1 3) (transformed_second_pos (mul_nonneg hq.le hp.1)
    (mul_nonneg hq.le (sub_nonneg.mpr hp.2)) ?_ hγ ha (cap_le_one t))
  rcases hp.1.eq_or_lt with h | h
  · right
    exact mul_pos hq (by rw [← h]; norm_num)
  · exact Or.inl (mul_pos hq h)

private def depthDiscount (t a : ℝ) : ℝ := discount t (physicalDepth a / t)

private theorem depthDiscount_smooth {t a : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 (depth t 1)) : ContDiffAt ℝ ω (depthDiscount t) a := by
  let x := fun z : ℝ => physicalDepth z / t
  have hx := ratio_legal ht ha
  have hpos : 0 < x a := hx.1
  have hgap : 0 < 1 - x a := sub_pos.mpr hx.2
  have hs : ContDiffAt ℝ ω x a := by dsimp [x, physicalDepth]; fun_prop
  change ContDiffAt ℝ ω (fun a => discount t (x a)) a
  unfold discount
  fun_prop (disch := positivity)

private theorem shareCost_sub {γ q t p r a : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (ha : a ∈ Ioo 0 (depth t 1)) :
    shareCost γ q t r a = shareCost γ q t p a - q * (r - p) * depthDiscount t a := by
  rw [shareCost_eq_endpoint hγ hq ht hp ha, shareCost_eq_endpoint hγ hq ht hr ha]
  unfold depthDiscount
  linarith only [endpoint_sub ht hp hr hq hγ (ratio_legal ht ha)]

private theorem shareCost_gradient_sub {γ q t p r a : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (ha : a ∈ Ioo 0 (depth t 1)) :
    deriv (shareCost γ q t r) a =
      deriv (shareCost γ q t p) a - q * (r - p) * deriv (depthDiscount t) a := by
  have h := ((shareCost_smooth (γ := γ) (q := q) (p := p) ha).differentiableAt
    (by simp)).hasDerivAt.fun_sub
    (((depthDiscount_smooth ht ha).differentiableAt (by simp)).hasDerivAt.const_mul (q * (r - p)))
  exact (h.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    exact shareCost_sub hγ hq ht hp hr hx)).deriv

private theorem attained_stationary {γ η t p : ℝ} {z : ℝ × ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1)
    (hz : z ∈ legalRatios) (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    let a := depth t z.1
    a ∈ Ioo 0 (depth t 1) ∧ deriv (shareCost γ (γ * η ^ 3) t p) a = 0 ∧
      allocationCost γ η t p z = shareCost γ (γ * η ^ 3) t p a := by
  dsimp only
  let q := γ * η ^ 3
  let F := shareCost γ q t p
  let a := depth t z.1
  have hz₁ : z.1 ∈ Ioo 0 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  have ha := depth_legal ht hz₁
  have hy := (allocation_attains_at_outer_endpoint hγ hη ht hp).2 z hz hm
  have hq : 0 ≤ q := by have := hη.1; positivity
  have he (u : ℝ) (hu : u ∈ Ioo 0 (depth t 1)) :
      F u = allocationCost γ η t p (physicalDepth u / t, 1) :=
    shareCost_eq_endpoint hγ.le hq ht hp hu
  have hratio : physicalDepth a / t = z.1 := by
    have hprod : t * z.1 ≤ 1 := (mul_le_of_le_one_left hz.1.le ht.2).trans hz₁.2.le
    rw [physical_depth hprod, mul_div_cancel_left₀ _ ht.1.ne']
  have hvalue : F a = allocationCost γ η t p z := by
    rw [he a ha, hratio, ← hy]
  have hmin : IsLocalMin F a := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
    rw [hvalue, he u hu]
    have hx := ratio_legal ht hu
    exact hm (show (physicalDepth u / t, 1) ∈ legalRatios from ⟨hx.1, hx.2, le_rfl⟩)
  exact ⟨ha, hmin.deriv_eq_zero, hvalue.symm⟩

private theorem attained_depth_derivative {γ η t p : ℝ} {opt : ℝ → ℝ × ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hp : p ∈ Ioo 0 1)
    (hopt : ∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧
      IsMinOn (allocationCost γ η t r) legalRatios (opt r)) :
    let q := γ * η ^ 3
    let a := fun r => depth t (opt r).1
    let H := deriv (deriv (shareCost γ q t p)) (a p)
    HasDerivAt a (q * deriv (depthDiscount t) (a p) / H) p := by
  dsimp only
  let q := γ * η ^ 3
  let a := fun r => depth t (opt r).1
  let F := shareCost γ q t
  let D := depthDiscount t
  let H := deriv (deriv (F p)) (a p)
  let G := fun z : ℝ × ℝ => deriv (F p) z.2 - q * (z.1 - p) * deriv D z.2
  have hq : 0 < q := by have := hη.1; positivity
  have hs (r : ℝ) (hr : r ∈ Ioo 0 1) :
      a r ∈ Ioo 0 (depth t 1) ∧ deriv (F r) (a r) = 0 ∧
        allocationCost γ η t r (opt r) = F r (a r) :=
    attained_stationary hγ hη ht (Ioo_subset_Icc_self hr) (hopt r hr).1 (hopt r hr).2
  have ha := (hs p hp).1
  have hH : 0 < H := shareCost_second_pos hγ hq ht (Ioo_subset_Icc_self hp) ha
  have hG : ContDiffAt ℝ 1 G (p, a p) := by
    have hF' : ContDiffAt ℝ 1 (deriv (F p)) (a p) :=
      (shareCost_smooth ha).derivWithin (by simp)
    have hD' : ContDiffAt ℝ 1 (deriv D) (a p) :=
      (depthDiscount_smooth ht ha).derivWithin (by simp)
    have hcoef : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => q * (z.1 - p)) (p, a p) := by
      fun_prop
    exact (hF'.comp (p, a p) contDiffAt_snd).sub
      (hcoef.mul (hD'.comp (p, a p) contDiffAt_snd))
  have hstrict := hG.hasStrictFDerivAt (by norm_num)
  have hmap : fderiv ℝ G (p, a p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      H • ContinuousLinearMap.id ℝ ℝ := by
    have hd := hstrict.hasFDerivAt.comp (a p)
      ((hasFDerivAt_const p (a p)).prodMk (hasFDerivAt_id (a p)))
    have hd' : HasFDerivAt (fun x : ℝ => G (p, x)) (H • ContinuousLinearMap.id ℝ ℝ) (a p) := by
      simp only [G, sub_self, mul_zero, zero_mul, sub_zero]
      have hscalar : HasDerivAt (deriv (F p)) H (a p) :=
        (((shareCost_smooth ha : ContDiffAt ℝ ω (F p) (a p)).derivWithin
          (m := 1) (by simp)).differentiableAt_one).hasDerivAt
      rw [show H • ContinuousLinearMap.id ℝ ℝ =
          ContinuousLinearMap.toSpanSingleton ℝ H by
        apply ContinuousLinearMap.ext
        intro x
        simp [mul_comm]]
      exact hscalar.hasFDerivAt
    exact hd.unique hd'
  have hinv : (fderiv ℝ G (p, a p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hmap]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := H⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hH.ne']
    · ext
      simp [hH.ne']
  let w := hstrict.implicitFunctionOfProdDomain hinv
  have hw : w p = a p :=
    (hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hwdiff : DifferentiableAt ℝ w p :=
    (hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt
  have hdw := hwdiff.hasDerivAt
  have he : ∀ᶠ r in 𝓝 p, G (r, w r) = 0 := by
    apply (hstrict.eventually_apply_implicitFunctionOfProdDomain hinv).mono
    intro r hr
    simpa [G, (hs p hp).2.1] using hr
  have hwmem : ∀ᶠ r in 𝓝 p, w r ∈ Ioo 0 (depth t 1) :=
    hdw.continuousAt.eventually (Ioo_mem_nhds (hw ▸ ha.1) (hw ▸ ha.2))
  have hagree : a =ᶠ[𝓝 p] w := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2, hwmem, he] with r hr hwr her
    have hg : deriv (F r) (w r) = 0 :=
      (shareCost_gradient_sub hγ.le hq.le ht (Ioo_subset_Icc_self hp)
        (Ioo_subset_Icc_self hr) hwr).trans her
    have hmono : StrictMonoOn (deriv (F r)) (Ioo 0 (depth t 1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · intro x hx
        exact ((shareCost_smooth hx : ContDiffAt ℝ ω (F r) x).derivWithin (m := 1)
          (by simp)).continuousAt.continuousWithinAt
      · exact fun x hx =>
        shareCost_second_pos hγ hq ht (Ioo_subset_Icc_self hr) (interior_subset hx)
    exact hmono.injOn (hs r hr).1 hwr ((hs r hr).2.1.trans hg.symm)
  have hdiff : HasDerivAt (fun r => G (r, w r))
      (H * deriv w p - q * deriv D (a p)) p := by
    have hF' := (((shareCost_smooth ha : ContDiffAt ℝ ω (F p) (a p)).derivWithin
      (m := 1) (by simp)).differentiableAt_one).hasDerivAt
    rw [← hw] at hF'
    have hD' := ((depthDiscount_smooth ht ha).derivWithin (m := 1) (by simp)).differentiableAt_one
    rw [← hw] at hD'
    convert (hF'.comp p hdw).fun_sub
      ((((hasDerivAt_id p).sub_const p).const_mul q).fun_mul (hD'.hasDerivAt.comp p hdw)) using 1
    · rfl
    · simp [hw, H, D, F]
  have heq : (fun r => G (r, w r)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := he
  have hzero := hdiff.deriv.symm.trans (heq.deriv_eq.trans (hasDerivAt_const p (0 : ℝ)).deriv)
  have hwd : deriv w p = q * deriv D (a p) / H :=
    (eq_div_iff hH.ne').2 (by linarith only [hzero, mul_comm H (deriv w p)])
  rw [hwd] at hdw
  exact hdw.congr_of_eventuallyEq hagree

private theorem attained_discount_stationary_iff {γ η t p : ℝ} {z : ℝ × ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hp : p ∈ Ioo 0 1)
    (hz : z ∈ legalRatios) (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    deriv (depthDiscount t) (depth t z.1) = 0 ↔ η ^ 3 * threshold (criticalParameter t) = 1 := by
  let q := γ * η ^ 3
  let F := shareCost γ q t
  have hq : 0 < q := mul_pos hγ (pow_pos hη.1 3)
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hp' := Ioo_subset_Icc_self hp
  obtain ⟨w, hw, hm₁⟩ := (allocation_attains_at_outer_endpoint hγ hη ht h₁).1
  obtain ⟨ha, hstat, _⟩ := attained_stationary hγ hη ht hp' hz hm
  obtain ⟨hb, hstat₁, _⟩ := attained_stationary hγ hη ht h₁ hw hm₁
  have hdiff := shareCost_gradient_sub hγ.le hq.le ht hp' h₁ ha
  rw [hstat, zero_sub] at hdiff
  have hphase := (phase_order hγ hη ht hp' h₁ hp.2 hz hw hm hm₁).2.2.1
  have hmono : StrictMonoOn (deriv (F 1)) (Ioo 0 (depth t 1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro x hx
      exact ((shareCost_smooth hx : ContDiffAt ℝ ω (F 1) x).derivWithin (m := 1)
        (by simp)).continuousAt.continuousWithinAt
    · exact fun x hx => shareCost_second_pos hγ hq ht h₁ (interior_subset hx)
  constructor
  · intro hzero
    rw [hzero, mul_zero, neg_zero] at hdiff
    have he := hmono.injOn hb ha (hstat₁.trans hdiff.symm)
    have hphysical (u : ℝ × ℝ) (hu : u ∈ legalRatios) :
        physicalDepth (depth t u.1) = t * u.1 :=
      physical_depth ((mul_le_of_le_one_left hu.1.le ht.2).trans (hu.2.1.le.trans hu.2.2))
    exact hphase.mp (mul_left_cancel₀ ht.1.ne'
      ((hphysical w hw).symm.trans ((congrArg physicalDepth he).trans (hphysical z hz))))
  · intro hzero
    have he := congrArg (depth t) (hphase.mpr hzero)
    rw [he, hdiff, neg_eq_zero, mul_eq_zero] at hstat₁
    exact hstat₁.resolve_left (mul_pos hq (sub_pos.mpr hp.2)).ne'

/-- The attained original cost has an exact second share derivative at every interior share. -/
theorem weighted_anchor_share_curvature {γ η t : ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) :
    let q := γ * η ^ 3
    let readCost := fun input : ℝ × (ℝ × ℝ) => allocationCost γ η t input.1 input.2
    let cost := fun r z => readCost (r, z)
    ∀ (opt : ℝ → ℝ × ℝ),
      (∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧ IsMinOn (cost r) legalRatios (opt r)) →
      ∀ p ∈ Ioo 0 1,
        let b := 1 - Real.sqrt (1 - t)
        let a := fun r => 1 - Real.sqrt (1 - t * (opt r).1)
        let F := fun r u => t ^ 3 * transformedCost (q * r) (q * (1 - r)) γ (u, b)
        let D := fun u => discount t (physicalDepth u / t)
        let H := deriv (deriv (F p)) (a p)
        let m := fun r => cost r (opt r)
        a p ∈ Ioo 0 b ∧
          m p = F p (a p) ∧ m p = endpoint γ q t p (physicalDepth (a p) / t) ∧
          0 < H ∧ HasDerivAt m (-q * D (a p)) p ∧
          HasDerivAt (deriv m) (-(q ^ 2 * deriv D (a p) ^ 2) / H) p ∧
          (deriv (deriv m) p = 0 ↔ η ^ 3 * threshold (criticalParameter t) = 1) := by
  intro q readCost cost opt hopt p hp b a F D H m
  change (∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧
    IsMinOn (allocationCost γ η t r) legalRatios (opt r)) at hopt
  let u := fun r => depth t (opt r).1
  let f := shareCost γ q t
  let d := depthDiscount t
  let K := deriv (deriv (f p)) (u p)
  have hq : 0 < q := mul_pos hγ (pow_pos hη.1 3)
  have hs (r : ℝ) (hr : r ∈ Ioo 0 1) :
      u r ∈ Ioo 0 (depth t 1) ∧ deriv (f r) (u r) = 0 ∧ m r = f r (u r) :=
    attained_stationary hγ hη ht (Ioo_subset_Icc_self hr) (hopt r hr).1 (hopt r hr).2
  have hbranch (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt u (q * deriv d (u r) / deriv (deriv (f r)) (u r)) r :=
    attained_depth_derivative hγ hη ht hr hopt
  have hfirst (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt m (-q * d (u r)) r := by
    obtain ⟨ha, hstat, _⟩ := hs r hr
    have hd := (depthDiscount_smooth ht ha).differentiableAt (by simp) |>.hasDerivAt
    have hf : HasDerivAt (f r) 0 (u r) := by
      rw [← hstat]
      exact ((shareCost_smooth ha : ContDiffAt ℝ ω (f r) (u r)).differentiableAt
        (by simp)).hasDerivAt
    have hu := hbranch r hr
    have hslope : HasDerivAt (fun s => f r (u s) - q * (s - r) * d (u s)) (-q * d (u r)) r := by
      convert (hf.comp r hu).fun_sub
        ((((hasDerivAt_id r).sub_const r).const_mul q).fun_mul (hd.comp r hu)) using 1
      · rfl
      · simp [d]
    apply hslope.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hsr
    rw [(hs s hsr).2.2]
    exact shareCost_sub hγ.le hq.le ht (Ioo_subset_Icc_self hr)
      (Ioo_subset_Icc_self hsr) (hs s hsr).1
  have ha := (hs p hp).1
  have hK : 0 < K := shareCost_second_pos hγ hq ht (Ioo_subset_Icc_self hp) ha
  have he : deriv m =ᶠ[𝓝 p] fun r => -q * d (u r) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with r hr
    exact (hfirst r hr).deriv
  have hsecond : HasDerivAt (deriv m) (-(q ^ 2 * deriv d (u p) ^ 2) / K) p := by
    have hd := (depthDiscount_smooth ht ha).differentiableAt (by simp) |>.hasDerivAt
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert ((hd.comp p (hbranch p hp)).const_mul (-q)) using 1
    · rfl
    · change -(q ^ 2 * deriv d (u p) ^ 2) / K = -q * (deriv d (u p) * (q * deriv d (u p) / K))
      ring
  have hzero : deriv (deriv m) p = 0 ↔ η ^ 3 * threshold (criticalParameter t) = 1 := by
    rw [hsecond.deriv, div_eq_zero_iff, or_iff_left hK.ne', neg_eq_zero, mul_eq_zero,
      or_iff_right (pow_ne_zero 2 hq.ne'), pow_eq_zero_iff (by decide : 2 ≠ 0)]
    exact attained_discount_stationary_iff hγ hη ht hp (hopt p hp).1 (hopt p hp).2
  have hf : f = F := by
    funext r x
    simp [f, F, shareCost, depth, b]
  have hHK : K = H := by
    unfold K H
    rw [hf]
    rfl
  refine ⟨?_, (hs p hp).2.2.trans ?_, ?_, hHK ▸ hK, hfirst p hp, hHK ▸ hsecond, hzero⟩
  · simpa only [u, a, b, depth, mul_one] using ha
  · rw [hf]
    rfl
  · exact (hs p hp).2.2.trans
      (shareCost_eq_endpoint hγ.le hq.le ht (Ioo_subset_Icc_self hp) ha)

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
