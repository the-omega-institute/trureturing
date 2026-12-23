/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleCurvature
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ParametricIntegral]
   utility: none
   digest: The extended quadratic gap quotient has strictly positive curvature. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Omega original.

The weighted fourth derivative gives the curvature of the extended gap quotient.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient quadraticGapQuotient_eq_integral normalizedCost_smooth_fourth_pos)

private theorem gap_integral {t a r : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hstat : deriv (normalizedCost t) a = 0) :
    quadraticGapQuotient (normalizedCost t) a r =
      ∫ s in (0 : ℝ)..1, (1 - s) * iteratedDeriv 2 (normalizedCost t) (a + s * (r - a)) := by
  rw [quadraticGapQuotient_eq_integral ha hr
    (fun _ hx => (normalizedCost_smooth_fourth_pos ht hx).1.of_le (by norm_num)) hstat]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show (1-s)*a+s*r = a + s*(r-a) by ring]

private theorem segment_in_interval {J : Set ℝ} (hJ : Convex ℝ J)
    {a x s : ℝ} (ha : a ∈ J) (hx : x ∈ J) (hs : s ∈ Icc 0 1) :
    a + s * (x - a) ∈ J := by
  rw [show a + s * (x - a) = (1 - s) * a + s * x by ring]
  exact hJ ha hx (sub_nonneg.mpr hs.2) hs.1 (by ring)

private theorem weighted_affine_integral_hasDerivAt {a x : ℝ} {g g' w : ℝ → ℝ}
    (ha : a ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hg : ContinuousOn g (Ioo 0 1)) (hg' : ContinuousOn g' (Ioo 0 1))
    (hderiv : ∀ y ∈ Ioo 0 1, HasDerivAt g (g' y) y) (hw : Continuous w) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..1, w s * g (a + s * (y - a)))
      (∫ s in (0 : ℝ)..1, (w s * s) * g' (a + s * (x - a))) x := by
  let l := min a x / 2
  let u := (max a x + 1) / 2
  have hl : 0 < l := div_pos (lt_min ha.1 hx.1) (by norm_num)
  have hu : u < 1 := by
    dsimp [u]
    linarith [max_lt ha.2 hx.2]
  have hmin : l < min a x := by
    dsimp [l]
    linarith [lt_min ha.1 hx.1]
  have hmax : max a x < u := by
    dsimp [u]
    linarith [max_lt ha.2 hx.2]
  have haJ : a ∈ Icc l u :=
    ⟨(hmin.trans_le (min_le_left _ _)).le, ((le_max_left _ _).trans_lt hmax).le⟩
  have hxl : l < x := hmin.trans_le (min_le_right _ _)
  have hxu : x < u := (le_max_right _ _).trans_lt hmax
  have hxJ : x ∈ Icc l u := ⟨hxl.le, hxu.le⟩
  have hJ : Icc l u ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hy => ⟨hl.trans_le hy.1, hy.2.trans_lt hu⟩
  have hnhds : Icc l u ∈ 𝓝 x := Icc_mem_nhds hxl hxu
  have harg {y s : ℝ} (hy : y ∈ Icc l u) (hs : s ∈ Icc 0 1) :
      a + s * (y - a) ∈ Icc l u :=
    segment_in_interval (convex_Icc l u) haJ hy hs
  have hslice {v b : ℝ → ℝ} (hv : ContinuousOn v (Ioo 0 1)) (hb : Continuous b)
      {y : ℝ} (hy : y ∈ Icc l u) :
      ContinuousOn (fun s => b s * v (a + s * (y - a))) (Icc 0 1) :=
    hb.continuousOn.mul (hv.comp (by fun_prop) (fun _ hs => hJ (harg hy hs)))
  have hw' : Continuous (fun s : ℝ => w s * s) := hw.mul continuous_id
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => (w p.2 * p.2) * g' (a + p.2 * (p.1 - a)))
      (Icc l u ×ˢ Icc (0 : ℝ) 1) :=
    (hw'.comp continuous_snd).continuousOn.mul
      (hg'.comp (by fun_prop) (fun _ hp => hJ (harg hp.1 hp.2)))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun y s => w s * g (a + s * (y - a)))
    (F' := fun y s => (w s * s) * g' (a + s * (y - a)))
    (bound := fun _ => C) hnhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hnhds] with y hy
    rw [uIoc_of_le zero_le_one]
    exact ((hslice hg hw hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (hslice hg hw hxJ).intervalIntegrable_of_Icc zero_le_one
  · rw [uIoc_of_le zero_le_one]
    exact ((hslice hg' hw' hxJ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [] with s hs y hy
    rw [uIoc_of_le zero_le_one] at hs
    exact hC (y, s) ⟨hy, Ioc_subset_Icc_self hs⟩
  · exact continuous_const.intervalIntegrable ..
  · filter_upwards [] with s hs y hy
    rw [uIoc_of_le zero_le_one] at hs
    have hline : HasDerivAt (fun z : ℝ => a + s * (z - a)) s y := by
      simpa using (((hasDerivAt_id y).sub_const a).const_mul s).const_add a
    have h := ((hderiv _ (hJ (harg hy (Ioc_subset_Icc_self hs)))).comp y hline).const_mul (w s)
    convert h using 1
    · rfl
    · ring

private theorem continuousOn_iteratedDeriv {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo 0 1, ContDiffAt ℝ 4 f x) {n : ℕ} (hn : (n : ℕ∞ω) ≤ 4) :
    ContinuousOn (iteratedDeriv n f) (Ioo 0 1) := by
  have hd : ContDiffOn ℝ 4 f (Ioo 0 1) := fun x hx => (hf x hx).contDiffWithinAt
  have hu : UniqueDiffOn ℝ (Ioo (0 : ℝ) 1) := isOpen_Ioo.uniqueDiffOn
  exact (hd.continuousOn_iteratedDerivWithin hn hu).congr (fun x hx =>
    (iteratedDerivWithin_eq_iteratedDeriv hu ((hf x hx).of_le hn) hx).symm)

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo 0 1, ContDiffAt ℝ 4 f x) {n : ℕ} (hn : (n : ℕ∞ω) < 4)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  have hu : UniqueDiffOn ℝ (insert x (univ : Set ℝ)) := by
    simpa only [insert_eq_of_mem (mem_univ x)] using
      (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ))
  have hd := (hf x hx).contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin hn hu
  rw [iteratedDerivWithin_univ, differentiableWithinAt_univ] at hd
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

/-- The exact curvature is positive at every interior ratio, including the anchor. -/
theorem gap_quotient_curvature :
    let profile := normalizedCost
    ∀ t a r : ℝ, t ∈ Ioc 0 1 → a ∈ Ioo 0 1 → r ∈ Ioo 0 1 →
      deriv (profile t) a = 0 →
      (iteratedDeriv 2 (quadraticGapQuotient (profile t) a) r =
        ∫ s in (0 : ℝ)..1, s ^ 2 * (1 - s) * iteratedDeriv 4 (profile t) (a + s * (r - a))) ∧
      0 < ∫ s in (0 : ℝ)..1, s ^ 2 * (1 - s) * iteratedDeriv 4 (profile t) (a + s * (r - a)) := by
  dsimp only
  intro t a r ht ha hr hstat
  let f := normalizedCost t
  have hf (x : ℝ) (hx : x ∈ Ioo 0 1) : ContDiffAt ℝ 4 f x :=
    (normalizedCost_smooth_fourth_pos ht hx).1
  have hc₂ := continuousOn_iteratedDeriv hf (n := 2) (by norm_num)
  have hc₃ := continuousOn_iteratedDeriv hf (n := 3) (by norm_num)
  have hc₄ := continuousOn_iteratedDeriv hf (n := 4) (by norm_num)
  have hw : Continuous (fun s : ℝ => 1 - s) := by fun_prop
  let Q := quadraticGapQuotient f a
  let dQ (y : ℝ) :=
    ∫ s in (0 : ℝ)..1, ((1 - s) * s) * iteratedDeriv 3 f (a + s * (y - a))
  have hfirst (y : ℝ) (hy : y ∈ Ioo 0 1) : HasDerivAt Q (dQ y) y := by
    have h := weighted_affine_integral_hasDerivAt ha hy hc₂ hc₃
      (fun _ hz => hasDerivAt_iteratedDeriv hf (n := 2) (by norm_num) hz) hw
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact gap_integral ht ha hz hstat
  have hsecond := weighted_affine_integral_hasDerivAt ha hr hc₃ hc₄
    (fun _ hz => hasDerivAt_iteratedDeriv hf (n := 3) (by norm_num) hz)
    (hw.mul continuous_id)
  let k (s : ℝ) := s^2 * (1 - s) * iteratedDeriv 4 f (a + s * (r - a))
  have hn : (∫ s in (0 : ℝ)..1, ((1 - s) * s * s) * iteratedDeriv 4 f (a + s * (r - a))) =
      ∫ s in (0 : ℝ)..1, k s := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [k]
    ring
  have he : deriv Q =ᶠ[𝓝 r] dQ := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact (hfirst y hy).deriv
  have hk : ContinuousOn k (Icc 0 1) := by
    apply ContinuousOn.mul
    · fun_prop
    exact hc₄.comp (by fun_prop) (fun _ hs => segment_in_interval (convex_Ioo ..) ha hr hs)
  change iteratedDeriv 2 Q r = (∫ s in (0 : ℝ)..1, k s) ∧
    0 < ∫ s in (0 : ℝ)..1, k s
  constructor
  · rw [show iteratedDeriv 2 Q = deriv (iteratedDeriv 1 Q) from iteratedDeriv_succ,
      iteratedDeriv_one]
    exact ((hsecond.congr_of_eventuallyEq he).deriv).trans hn
  · apply intervalIntegral.integral_pos zero_lt_one hk
    · intro s hs
      have hpos := (normalizedCost_smooth_fourth_pos ht
        (segment_in_interval (convex_Ioo ..) ha hr (Ioc_subset_Icc_self hs))).2
      exact mul_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs.2)) hpos.le
    · have hs : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
      have hpos := (normalizedCost_smooth_fourth_pos ht
        (segment_in_interval (convex_Ioo ..) ha hr (Ioo_subset_Icc_self hs))).2
      exact ⟨1 / 2, Ioo_subset_Icc_self hs,
        mul_pos (mul_pos (pow_pos hs.1 _) (sub_pos.mpr hs.2)) hpos⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature
