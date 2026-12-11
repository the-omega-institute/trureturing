/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedHessianCapExpansion
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedHessianCapExpansion
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: The weighted directional Hessian admits a uniform first-order expansion in the cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion

private def capResidual (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((1-c*z.1)^2 + (1-c*z.2)^2 + 2) /
    (2*z.1*z.2*(2-c*z.1)*(2-c*z.2))

private def anchorSecond (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1+z.2)*(z.1^2+z.1*z.2+z.2^2) /
    (2*z.1^2*z.2^2*(2-c*(z.1+z.2)))

private theorem split_at_finite_cap {c u v : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hg : v-u ≠ 0)
    (hcu : 2-c*u ≠ 0) (hcv : 2-c*v ≠ 0) (hcs : 2-c*u-c*v ≠ 0) :
    normalizeCost 0 1 0 c (u,v) - normalizeCost 0 0 1 c (u,v) -
      normalizeCost 1 0 0 c (u,v) = c * capResidual c (u,v) := by
  unfold normalizeCost capResidual
  dsimp only
  field_simp [hu, hv, hg, hcu, hcv, hcs]
  ring

private theorem residual_smooth {c : ℝ} {z : ℝ × ℝ}
    (hu : z.1 ≠ 0) (hv : z.2 ≠ 0)
    (hcu : 2-c*z.1 ≠ 0) (hcv : 2-c*z.2 ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun p : ℝ × (ℝ × ℝ) => capResidual p.1 p.2) (c,z) := by
  unfold capResidual
  have hden : (2*z.1*z.2*(2-c*z.1)*(2-c*z.2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) hv) hcu) hcv
  fun_prop

private theorem anchor_cap_expansion {c u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : 2-c*u-c*v ≠ 0) :
    normalizeCost 1 0 0 c (u,v) =
      limitingCost 1 0 0 (u,v) + c * (1 / (2*u*v)) + c^2 * anchorSecond c (u,v) := by
  have hs' : 2-c*(u+v) ≠ 0 := by
    have h : 2-c*(u+v) = 2-c*u-c*v := by ring
    rwa [h]
  unfold normalizeCost limitingCost anchorSecond
  dsimp only
  field_simp [hu, hv, hs, hs']
  ring

private def anchorDen (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  2*z.1^2*z.2^2*(2-c*(z.1+z.2))

private theorem anchorSecond_smoothOn :
    ContDiffOn ℝ 2 (fun p : ℝ × (ℝ × ℝ) => anchorSecond p.1 p.2)
      {p : ℝ × (ℝ × ℝ) | anchorDen p.1 p.2 ≠ 0} := by
  intro p hp
  change anchorDen p.1 p.2 ≠ 0 at hp
  apply ContDiffAt.contDiffWithinAt
  unfold anchorSecond
  unfold anchorDen at hp
  fun_prop

private def anchorFirst (z : ℝ × ℝ) : ℝ := 1 / (2 * z.1 * z.2)

private theorem anchor_cap_hessian_expansion_at {c : ℝ} {z : ℝ × ℝ}
    (hu : 0 < z.1) (hv : 0 < z.2) (hs : 0 < 2 - c * z.1 - c * z.2)
    (d : ℝ × ℝ) :
    lineHessian (normalizeCost 1 0 0 c) z d =
      lineHessian (limitingCost 1 0 0) z d + c * lineHessian anchorFirst z d +
        c ^ 2 * lineHessian (anchorSecond c) z d := by
  let line := fun t : ℝ => t • d + z
  have hl : Continuous line := by dsimp [line]; fun_prop
  have hU := hl.fst.continuousAt.eventually_ne (by simpa [line] using hu.ne' : (line 0).1 ≠ 0)
  have hV := hl.snd.continuousAt.eventually_ne (by simpa [line] using hv.ne' : (line 0).2 ≠ 0)
  have hsCont : Continuous (fun t => 2 - c * (line t).1 - c * (line t).2) := by fun_prop
  have hS := hsCont.continuousAt.eventually_ne (by simpa [line] using hs.ne' :
    2 - c * (line 0).1 - c * (line 0).2 ≠ 0)
  have hEq : (fun t => normalizeCost 1 0 0 c (line t)) =ᶠ[𝓝 0]
      (fun t => (limitingCost 1 0 0 (line t) + c * anchorFirst (line t)) +
        c ^ 2 * anchorSecond c (line t)) := by
    filter_upwards [hU, hV, hS] with t hU hV hS
    exact anchor_cap_expansion hU hV hS
  have hf : ContDiffAt ℝ 2 (limitingCost 1 0 0) z := by
    have hFun : limitingCost 1 0 0 = fun w => 1 / (w.1 ^ 2 * w.2) + 1 / (w.1 * w.2 ^ 2) := by
      funext w
      simp [limitingCost]
    rw [hFun]
    fun_prop (disch := positivity)
  have hK : ContDiffAt ℝ 2 anchorFirst z := by
    unfold anchorFirst
    fun_prop (disch := positivity)
  have hR : ContDiffAt ℝ 2 (anchorSecond c) z := by
    have hs' : 0 < 2 - c * (z.1 + z.2) := by linarith [mul_add c z.1 z.2]
    have hDen : 2 * z.1 ^ 2 * z.2 ^ 2 * (2 - c * (z.1 + z.2)) ≠ 0 := by positivity
    unfold anchorSecond
    fun_prop (disch := exact hDen)
  calc
    _ = lineHessian (fun w => (limitingCost 1 0 0 w + c * anchorFirst w) +
        c ^ 2 * anchorSecond c w) z d := hEq.iteratedDeriv_eq 2
    _ = _ := by
      rw [lineHessian_add (hf.add (contDiffAt_const.mul hK)) (contDiffAt_const.mul hR),
        lineHessian_add hf (contDiffAt_const.mul hK)]
      unfold lineHessian
      rw [iteratedDeriv_const_mul_field c (fun t : ℝ => anchorFirst (t • d + z)),
        iteratedDeriv_const_mul_field (c ^ 2) (fun t : ℝ => anchorSecond c (t • d + z))]

private theorem bounded_depth_hessian_on_box {δ : ℝ}
    {F : ℝ × (ℝ × ℝ) → ℝ} {W : Set (ℝ × (ℝ × ℝ))}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    (hBox : (Icc (0:ℝ) (1/2) ×ˢ (Icc δ 1 ×ˢ Icc δ 1)) ⊆ W) :
    ∃ M ≥ 0, ∀ {c u v : ℝ}, c ∈ Icc 0 (1/2) → u ∈ Icc δ 1 → v ∈ Icc δ 1 →
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      |lineHessian (fun z => F (c,z)) (u,v) d| ≤ M := by
  let K := (Icc (0:ℝ) (1/2) ×ˢ (Icc δ 1 ×ˢ Icc δ 1)) ×ˢ
    (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)
  let H := fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
    iteratedFDeriv ℝ 2 F p.1 (fun _ => ((0:ℝ),p.2))
  have hKW (p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) (hp : p ∈ K) : p.1 ∈ W :=
    hBox hp.1
  have hH : ContinuousOn H K := fun p hp =>
    (directionalHessian_continuousAt
      ((hF _ (hKW p hp)).contDiffAt (hW.mem_nhds (hKW p hp)))).continuousWithinAt
  obtain ⟨m, hm⟩ := hK.bddAbove_image hH.abs
  refine ⟨max m 0, le_max_right _ _, ?_⟩
  intro c u v hc hu hv d hd
  have hcoord (x y : ℝ) (h : x^2 + y^2 = 1) : x ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    have hs : x^2 ≤ (1:ℝ)^2 := by nlinarith [sq_nonneg y]
    simpa only [abs_one] using sq_le_sq.mp hs
  let p := ((c,(u,v)),d)
  have hd' : d.1^2 + d.2^2 = 1 := hd
  have hp : p ∈ K := ⟨⟨hc,hu,hv⟩, hcoord _ _ hd', hcoord _ _ (by rwa [add_comm])⟩
  have hEq : lineHessian (fun z => F (c,z)) (u,v) d = H p := by
    simpa [lineHessian, H, p, Prod.smul_mk] using
      (line_second_eq_second_frechet hW hF (hKW p hp) (0,d))
  rw [hEq]
  exact (hm ⟨p,hp,rfl⟩).trans (le_max_left _ _)

private theorem anchor_remainder_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ 0, ∀ {c : ℝ} {z d : ℝ × ℝ},
      c ∈ Icc (0 : ℝ) (1 / 2) → z.1 ∈ Icc δ 1 → z.2 ∈ Icc δ 1 →
      euclideanSquare d = 1 →
      |lineHessian (normalizeCost 1 0 0 c) z d -
        lineHessian (limitingCost 1 0 0) z d - c * lineHessian anchorFirst z d| ≤ M * c^2 := by
  let W := {p : ℝ × (ℝ × ℝ) | anchorDen p.1 p.2 ≠ 0}
  have hCont : Continuous (fun p : ℝ × (ℝ × ℝ) => anchorDen p.1 p.2) := by
    unfold anchorDen
    fun_prop
  have hW : IsOpen W := isOpen_ne.preimage hCont
  have hDen {c : ℝ} {z : ℝ × ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 2))
      (hu : z.1 ∈ Icc δ 1) (hv : z.2 ∈ Icc δ 1) :
      0 < 2 - c * z.1 - c * z.2 := by
    have hcu := mul_le_of_le_one_right hc.1 hu.2
    have hcv := mul_le_of_le_one_right hc.1 hv.2
    linarith [hc.2]
  have hBox : (Icc (0:ℝ) (1/2) ×ˢ (Icc δ 1 ×ˢ Icc δ 1)) ⊆ W := by
    rintro ⟨c,u,v⟩ ⟨hc,hu,hv⟩
    have hu' := hδ.trans_le hu.1
    have hv' := hδ.trans_le hv.1
    have hs : 0 < 2 - c * (u+v) := by linarith [hDen hc hu hv, mul_add c u v]
    change anchorDen c (u,v) ≠ 0
    unfold anchorDen
    positivity
  obtain ⟨M,hM,hAll⟩ := bounded_depth_hessian_on_box hW anchorSecond_smoothOn hBox
  refine ⟨M,hM,?_⟩
  intro c z d hc hu hv hd
  have hBound : |lineHessian (anchorSecond c) z d| ≤ M := hAll hc hu hv d hd
  rw [anchor_cap_hessian_expansion_at (hδ.trans_le hu.1) (hδ.trans_le hv.1)
      (hDen hc hu hv)]
  rw [show lineHessian (limitingCost 1 0 0) z d + c * lineHessian anchorFirst z d +
      c^2 * lineHessian (anchorSecond c) z d - lineHessian (limitingCost 1 0 0) z d -
      c * lineHessian anchorFirst z d = c^2 * lineHessian (anchorSecond c) z d by ring,
    abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm M]
  exact mul_le_mul_of_nonneg_left hBound (sq_nonneg c)

private theorem normalizeCost_weight_reduction {c u v α β γ : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hg : v-u ≠ 0)
    (hcu : 2-c*u ≠ 0) (hcv : 2-c*v ≠ 0) (hcs : 2-c*u-c*v ≠ 0) :
    normalizeCost α β γ c (u,v) =
      normalizeCost (α+β) 0 (β+γ) c (u,v) + (β*c) * capResidual c (u,v) := by
  have h := congrArg (β * ·) (split_at_finite_cap hu hv hg hcu hcv hcs)
  calc
    _ = normalizeCost (α+β) 0 (β+γ) c (u,v) +
        β * (normalizeCost 0 1 0 c (u,v) - normalizeCost 0 0 1 c (u,v) -
          normalizeCost 1 0 0 c (u,v)) := by
      simp only [normalizeCost, zero_mul, zero_add, add_zero, one_mul]
      ring
    _ = _ := by rw [h]; ring

private theorem normalized_weight_reduction_hessian {c α β γ : ℝ}
    (hc : c ∈ Icc 0 1) {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    lineHessian (normalizeCost α β γ c) z d =
      lineHessian (normalizeCost (α+β) 0 (β+γ) c) z d +
        (β*c) * lineHessian (capResidual c) z d := by
  have hDom := mem_rationalDomain hc hz
  obtain ⟨hu, huv, hLeft, hOuter, hRest⟩ : 0 < z.1 ∧ z.1 < z.2 ∧
      0 < 2-c*z.1 ∧ 0 < 2-c*z.2 ∧ 0 < 2-c*z.1-c*z.2 := hDom
  have hv := hu.trans huv
  have hR : ContDiffAt ℝ 2 (capResidual c) z :=
    (residual_smooth hu.ne' hv.ne' hLeft.ne' hOuter.ne' 2).comp z
      (by fun_prop : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => (c,x)) z)
  have hF := normalizeCost_slice_smoothAt (α := α+β) (β := 0) (γ := β+γ) (mem_rationalDomain hc hz)
  let line := fun t : ℝ => t • d + z
  have hl : Continuous line := by dsimp [line]; fun_prop
  let good := {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧
    0 < 2-c*x.1 ∧ 0 < 2-c*x.2 ∧ 0 < 2-c*x.1-c*x.2}
  have hOpen : IsOpen good := by
    refine (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter ?_)
    refine (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : ℝ × ℝ => 2-c*x.1))).inter ?_
    exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : ℝ × ℝ => 2-c*x.2))).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : ℝ × ℝ => 2-c*x.1-c*x.2)))
  have hGood : ∀ᶠ t : ℝ in 𝓝 0, line t ∈ good :=
    hl.continuousAt (hOpen.mem_nhds
      (by simpa [line] using (show z ∈ good from ⟨hu,huv,hLeft,hOuter,hRest⟩)))
  have he : (fun t => normalizeCost α β γ c (line t)) =ᶠ[𝓝 0]
      (fun t => normalizeCost (α+β) 0 (β+γ) c (line t) + (β*c) * capResidual c (line t)) := by
    filter_upwards [hGood] with t ht
    obtain ⟨ha,hab,h1,h2,h3⟩ : 0 < (line t).1 ∧ (line t).1 < (line t).2 ∧
        0 < 2-c*(line t).1 ∧ 0 < 2-c*(line t).2 ∧ 0 < 2-c*(line t).1-c*(line t).2 := ht
    exact normalizeCost_weight_reduction ha.ne' (ha.trans hab).ne' (sub_pos.mpr hab).ne'
      h1.ne' h2.ne' h3.ne'
  calc
    _ = lineHessian (fun x => normalizeCost (α+β) 0 (β+γ) c x + (β*c) * capResidual c x) z d :=
      he.iteratedDeriv_eq 2
    _ = _ := by
      rw [lineHessian_add hF (contDiffAt_const.mul hR)]
      unfold lineHessian
      rw [iteratedDeriv_const_mul_field (β*c) (fun t => capResidual c (t • d + z))]

private theorem cap_residual_hessian_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ 0, ∀ {c u v : ℝ}, c ∈ Icc 0 (1/2) → u ∈ Icc δ 1 → v ∈ Icc δ 1 →
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      |lineHessian (capResidual c) (u,v) d| ≤ M := by
  let W := {p : ℝ × (ℝ × ℝ) | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
    2-p.1*p.2.1 ≠ 0 ∧ 2-p.1*p.2.2 ≠ 0}
  have hW : IsOpen W := by
    refine (isOpen_ne.preimage continuous_snd.fst).inter
      ((isOpen_ne.preimage continuous_snd.snd).inter ?_)
    exact (isOpen_ne.preimage (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) => 2-p.1*p.2.1))).inter
      (isOpen_ne.preimage (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) => 2-p.1*p.2.2)))
  have hSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (ℝ × ℝ) => capResidual p.1 p.2) W := by
    intro p hp
    obtain ⟨hu,hv,h1,h2⟩ : p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
      2-p.1*p.2.1 ≠ 0 ∧ 2-p.1*p.2.2 ≠ 0 := hp
    exact (residual_smooth hu hv h1 h2 2).contDiffWithinAt
  apply bounded_depth_hessian_on_box hW hSmooth
  rintro ⟨c,u,v⟩ ⟨hc,hu,hv⟩
  have hcu := mul_le_of_le_one_right hc.1 hu.2
  have hcv := mul_le_of_le_one_right hc.1 hv.2
  exact ⟨(hδ.trans_le hu.1).ne', (hδ.trans_le hv.1).ne',
    by linarith [hc.2], by linarith [hc.2]⟩

private theorem weighted_anchor_outer_hessian {a g c : ℝ} (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    lineHessian (normalizeCost a 0 g c) z d =
      a * lineHessian (normalizeCost 1 0 0 c) z d +
      g * lineHessian (normalizeCost 0 0 1 c) z d := by
  have hFun : normalizeCost a 0 g c = fun x =>
      a * normalizeCost 1 0 0 c x + g * normalizeCost 0 0 1 c x := by
    funext x
    simp only [normalizeCost, one_mul, zero_mul, add_zero, zero_add]
  have hDom := mem_rationalDomain hc hz
  rw [hFun, lineHessian_add
    (contDiffAt_const.mul (normalizeCost_slice_smoothAt hDom))
    (contDiffAt_const.mul (normalizeCost_slice_smoothAt hDom))]
  unfold lineHessian
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- Finite-cap comparison uniform over all nonnegative weight splits. -/
theorem weighted_cap_first_order :
    let readCost := fun p : ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ) =>
      normalizeCost p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    ∀ {δ : ℝ}, 0 < δ →
      ∃ C ≥ 0, ∀ {α β γ c : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → c ∈ Icc 0 (1/2) →
        ∀ {z d : ℝ × ℝ}, z ∈ depthTriangle 1 → δ ≤ z.1 → euclideanSquare d = 1 →
        |lineHessian (fun x => readCost (α, β, γ, c, x)) z d -
          lineHessian (limitingCost α β γ) z d -
          c * (α+β) * lineHessian (fun x => 1 / (2 * x.1 * x.2)) z d| ≤
        C * ((α+β)*c^2 + β*c +
          (β+γ) * (c*z.2) * lineHessian (limitingCost 0 0 1) z d) := by
  intro readCost δ hδ
  obtain ⟨A, hA, hAnchor⟩ := anchor_remainder_uniform hδ
  obtain ⟨B, hB, hResidual⟩ := cap_residual_hessian_bound hδ
  obtain ⟨E, hE, hOuter⟩ := normalized_outer_hessian_relative (b := 1/2) (by norm_num)
  let C := max A (max B E)
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left B E).trans (le_max_right A _)
  have hEC : E ≤ C := (le_max_right B E).trans (le_max_right A _)
  refine ⟨C, hA.trans hAC, ?_⟩
  intro α β γ c hα hβ hγ hc z d hz hdepth hd
  change |lineHessian (normalizeCost α β γ c) z d - _ -
    c * (α + β) * lineHessian anchorFirst z d| ≤ _
  have hCap : c ∈ Icc (0:ℝ) 1 := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hZeroCap : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hu : z.1 ∈ Icc δ 1 := ⟨hdepth, hz.2.1.le.trans hz.2.2⟩
  have hv : z.2 ∈ Icc δ 1 := ⟨hdepth.trans hz.2.1.le, hz.2.2⟩
  have hA' := hAnchor hc hu hv hd
  have hB' := hResidual hc hu hv d hd
  have hE' := hOuter hc hz.1.le hz.2.1 hz.2.2 d
  have hZeroA : normalizeCost 1 0 0 0 = limitingCost 1 0 0 := by
    funext x
    simp only [normalizeCost, limitingCost, zero_mul, sub_zero, one_mul,
      zero_div, add_zero]
    ring_nf
  have hZeroOuter := limitingHessian_eq (α := 0) (β := 0) (γ := 1) hz d
  have hH := normalized_weight_reduction_hessian (α := α) (β := β) (γ := γ) hCap hz d
  have hH0 := normalized_weight_reduction_hessian (α := α) (β := β) (γ := γ) hZeroCap hz d
  rw [weighted_anchor_outer_hessian hCap hz] at hH
  rw [weighted_anchor_outer_hessian hZeroCap hz, hZeroA, ← hZeroOuter,
    mul_zero, zero_mul, add_zero] at hH0
  rw [limitingHessian_eq (α := α) (β := β) (γ := γ) hz d, hH0, hH]
  let a := lineHessian (normalizeCost 1 0 0 c) z d -
    lineHessian (limitingCost 1 0 0) z d - c * lineHessian anchorFirst z d
  let o := lineHessian (normalizeCost 0 0 1 c) z d - lineHessian (limitingCost 0 0 1) z d
  let r := lineHessian (capResidual c) z d
  have ha : 0 ≤ α + β := add_nonneg hα hβ
  have hg : 0 ≤ β + γ := add_nonneg hβ hγ
  have hbc : 0 ≤ β*c := mul_nonneg hβ hc.1
  have hO0 : 0 ≤ lineHessian (limitingCost 0 0 1) z d := by
    open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit in
    have h := normalizedOuter_hessian_floor_extended (γ := 1) (c := 0) (by norm_num)
      hZeroCap ⟨hz.1.le, hz.2.1, hz.2.2⟩ d
    rw [← normalizeCost_pureOuter, ← hZeroOuter] at h
    have hvPos := hz.1.trans hz.2.1
    have hGap := sub_pos.mpr hz.2.1
    have hFloor : 0 ≤ 3 * (1:ℝ) * euclideanSquare d / (8 * z.2 ^ 2 * (z.2 - z.1)) := by
      rw [hd]
      positivity
    exact hFloor.trans h
  have hEbound : |o| ≤ C * (c * z.2) * lineHessian (limitingCost 0 0 1) z d := by
    exact hE'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC (mul_nonneg hc.1 (hz.1.trans hz.2.1).le)) hO0)
  change |(α+β) * lineHessian (normalizeCost 1 0 0 c) z d +
    (β+γ) * lineHessian (normalizeCost 0 0 1 c) z d + β*c*r -
    ((α+β) * lineHessian (limitingCost 1 0 0) z d +
      (β+γ) * lineHessian (limitingCost 0 0 1) z d) -
    c*(α+β)*lineHessian anchorFirst z d| ≤ _
  rw [show (α+β) * lineHessian (normalizeCost 1 0 0 c) z d +
    (β+γ) * lineHessian (normalizeCost 0 0 1 c) z d + β*c*r -
    ((α+β) * lineHessian (limitingCost 1 0 0) z d +
      (β+γ) * lineHessian (limitingCost 0 0 1) z d) -
    c*(α+β)*lineHessian anchorFirst z d =
    ((α+β)*a + (β+γ)*o) + β*c*r by dsimp only [a,o]; ring]
  calc
    _ ≤ (|(α+β)*a| + |(β+γ)*o|) + |β*c*r| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (α+β)*(C*c^2) +
        (β+γ)*(C*(c*z.2)*lineHessian (limitingCost 0 0 1) z d) + β*c*C := by
      rw [abs_mul (α+β), abs_mul (β+γ), abs_mul (β*c), abs_of_nonneg ha,
        abs_of_nonneg hg, abs_of_nonneg hbc]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (hA'.trans
          (mul_le_mul_of_nonneg_right hAC (sq_nonneg c))) ha)
          (mul_le_mul_of_nonneg_left hEbound hg))
        (mul_le_mul_of_nonneg_left (hB'.trans hBC) hbc)
    _ = _ := by ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
