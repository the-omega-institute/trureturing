/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffComplementaryCurvature
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffComplementaryCurvature
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Construct complementary cutoff densities with oscillating local rates and convergent normalized curvature. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.LHopital

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem complementaryProfileOfChart {d v : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 (1 / 4)))
    (hz : d 0 = 0)
    (hm : StrictMonoOn d (Icc 0 (1 / 4)))
    (hv : ContinuousOn v (Ioc 0 (1 / 4)))
    (hpos : ∀ s ∈ Ioc (0 : ℝ) (1 / 4), 1 / 4 ≤ v s)
    (hder : ∀ s ∈ Ioo (0 : ℝ) (1 / 4), HasDerivAt d (v s) s)
    (hrate : Tendsto (fun s : ℝ => d s / s) (𝓝[>] 0) (𝓝 (1 / 2))) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x ≤ 0, g x = 0) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 4),
        g (d s) = (s / 4) / v s ∧ (∫ x in (0 : ℝ)..d s, g x) = s ^ 2 / 8) ∧
      Tendsto (fun x : ℝ => (∫ t in (0 : ℝ)..x, g t) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have hright : 0 < d (1 / 4) := by
    rw [← hz]
    exact hm (left_mem_Icc.mpr hquarter.le) (right_mem_Icc.mpr hquarter.le) hquarter
  -- Clipping keeps the inverse chart defined on all of ℝ.
  let chart : Icc (0 : ℝ) (1 / 4) ≃ₜ Icc (0 : ℝ) (d (1 / 4)) :=
    ((hm.orderIso d (Icc 0 (1 / 4))).trans
      (orderIsoOfEq _ _ (by
        simpa only [hz] using hd.image_Icc_of_monotoneOn hquarter.le hm.monotoneOn))).toHomeomorph
  have hchart (s : Icc (0 : ℝ) (1 / 4)) : (chart s : ℝ) = d s := rfl
  let inverse : ℝ → ℝ := fun x => (chart.symm (projIcc 0 _ hright.le x) : ℝ)
  have hinverse : Continuous inverse :=
    continuous_subtype_val.comp (chart.symm.continuous.comp continuous_projIcc)
  have hinverse_mem (x : ℝ) : inverse x ∈ Icc (0 : ℝ) (1 / 4) :=
    (chart.symm (projIcc 0 _ hright.le x)).property
  have hinverse_chart {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) : inverse (d s) = s := by
    let a : Icc (0 : ℝ) (1 / 4) := ⟨s, hs⟩
    change (chart.symm (projIcc 0 _ hright.le (d s)) : ℝ) = s
    rw [← hchart a, projIcc_val, chart.symm_apply_apply]
  have hinverse_zero : inverse 0 = 0 := by
    simpa only [hz] using hinverse_chart (left_mem_Icc.mpr hquarter.le)
  have hinverse_nonpos (x : ℝ) (hx : x ≤ 0) : inverse x = 0 := by
    rw [← hinverse_zero]
    unfold inverse
    rw [projIcc_of_le_left hright.le hx, projIcc_left]
  have hchart_inverse {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (d (1 / 4))) : d (inverse x) = x := by
    change d (chart.symm (projIcc 0 _ hright.le x) : ℝ) = x
    rw [← hchart, chart.apply_symm_apply, projIcc_of_mem hright.le hx]

  let q : ℝ → ℝ := fun s => (s / 4) / v s
  have hq_zero : q 0 = 0 := by simp [q]
  have hq_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) : 0 ≤ q s ∧ q s ≤ s := by
    rcases hs.1.eq_or_lt with h | h
    · subst s
      simp [hq_zero]
    · have hvmin := hpos s ⟨h, hs.2⟩
      have hvpos : 0 < v s := hquarter.trans_le hvmin
      refine ⟨div_nonneg (div_nonneg hs.1 (by norm_num)) hvpos.le, ?_⟩
      exact (div_le_iff₀ hvpos).2 (by
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hvmin hs.1)
  -- The bound by s gives continuity at zero without a limit for v.
  have hq : ContinuousOn q (Icc (0 : ℝ) (1 / 4)) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      change Tendsto q (𝓝[Icc 0 (1 / 4)] (0 : ℝ)) (𝓝 (q 0))
      rw [hq_zero]
      have hmem : ∀ᶠ y in 𝓝[Icc 0 (1 / 4)] (0 : ℝ), y ∈ Icc (0 : ℝ) (1 / 4) :=
        self_mem_nhdsWithin
      exact squeeze_zero' (hmem.mono fun _ hy => (hq_bound hy).1)
        (hmem.mono fun _ hy => (hq_bound hy).2) (tendsto_id.mono_left nhdsWithin_le_nhds)
    · have hs' : s ∈ Ioc (0 : ℝ) (1 / 4) := ⟨h, hs.2⟩
      have hq' : ContinuousWithinAt q (Ioc (0 : ℝ) (1 / 4)) s :=
        (continuous_id.div_const 4).continuousWithinAt.div (hv s hs')
          (hquarter.trans_le (hpos s hs')).ne'
      apply hq'.mono_of_mem_nhdsWithin
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h),
        self_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) (1 / 4))] with y hy hy'
      exact ⟨hy, hy'.2⟩
  let g : ℝ → ℝ := fun x => q (inverse x)
  have hg : Continuous g := hq.comp_continuous hinverse hinverse_mem
  have hg_chart {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 4)) : g (d s) = (s / 4) / v s := by
    change q (inverse (d s)) = q s
    rw [hinverse_chart ⟨hs.1.le, hs.2⟩]

  let primitive : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hprimitive (x : ℝ) : HasDerivAt primitive (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
  have hprimitive_cont : Continuous primitive :=
    continuous_iff_continuousAt.2 fun x => (hprimitive x).continuousAt
  -- The two primitives have the same derivative in the chart interior.
  have hprimitive_chart {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 4)) :
      primitive (d s) = s ^ 2 / 8 := by
    let difference : ℝ → ℝ := fun u => primitive (d u) - u ^ 2 / 8
    have hcont : ContinuousOn difference (Icc (0 : ℝ) s) := by
      exact (hprimitive_cont.comp_continuousOn (hd.mono (Icc_subset_Icc_right hs.2))).sub
        ((continuous_id.pow 2).div_const 8).continuousOn
    have hdiff (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) s) : HasDerivAt difference 0 u := by
      have hu' : u ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hu.1, hu.2.trans_le hs.2⟩
      have hu_mem : u ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hu.1, hu'.2.le⟩
      have hv_ne : v u ≠ 0 := (hquarter.trans_le (hpos u hu_mem)).ne'
      have hcomp := (hprimitive (d u)).comp u (hder u hu')
      rw [hg_chart hu_mem, div_mul_cancel₀ _ hv_ne] at hcomp
      have hquad : HasDerivAt (fun w : ℝ => w ^ 2 / 8) (u / 4) u := by
        convert (hasDerivAt_pow 2 u).div_const 8 using 1
        ring
      simpa only [difference, Function.comp_apply, sub_self] using! hcomp.fun_sub hquad
    obtain ⟨_, _, hslope⟩ :=
      exists_hasDerivAt_eq_slope difference (fun _ => 0) hs.1 hcont hdiff
    have hzero : difference 0 = 0 := by simp [difference, primitive, hz]
    rw [hzero, sub_zero, sub_zero] at hslope
    have heq : difference s = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hs.1.ne'
    exact sub_eq_zero.mp heq

  refine ⟨g, hg, fun x => (hq_bound (hinverse_mem x)).1, ?_,
    fun s hs => ⟨hg_chart hs, hprimitive_chart hs⟩, ?_⟩
  · intro x hx
    change q (inverse x) = 0
    rw [hinverse_nonpos x hx, hq_zero]
  · have hlocal {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (d (1 / 4))) :
        inverse x ∈ Ioc (0 : ℝ) (1 / 4) := by
      have hleft : 0 < inverse x := by
        by_contra! h
        have hinv : inverse x = 0 := le_antisymm h (hinverse_mem x).1
        have hx' := hchart_inverse (show x ∈ Icc 0 _ from ⟨hx.1.le, hx.2⟩)
        rw [hinv, hz] at hx'
        exact hx.1.ne hx'
      exact ⟨hleft, (hinverse_mem x).2⟩
    have heventual : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc (0 : ℝ) (d (1 / 4)) :=
      Ioc_mem_nhdsGT hright
    have htendsto : Tendsto inverse (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, heventual.mono fun _ hx => (hlocal hx).1⟩
      have hcont : ContinuousAt inverse 0 := hinverse.continuousAt
      simpa only [hinverse_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hscaled :
        Tendsto (fun x : ℝ => (8 * (d (inverse x) / inverse x) ^ 2)⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
      have h := ((tendsto_const_nhds (x := (8 : ℝ))).mul ((hrate.comp htendsto).pow 2)).inv₀
        (by norm_num : (8 * (1 / 2 : ℝ) ^ 2) ≠ 0)
      rwa [show (8 * (1 / 2 : ℝ) ^ 2)⁻¹ = 1 / 2 by norm_num] at h
    apply hscaled.congr'
    filter_upwards [heventual] with x hx
    have hinv := hlocal hx
    have hdx := hchart_inverse (show x ∈ Icc 0 _ from ⟨hx.1.le, hx.2⟩)
    have hpx : primitive x = (inverse x) ^ 2 / 8 := by
      simpa only [hdx] using hprimitive_chart hinv
    change (8 * (d (inverse x) / inverse x) ^ 2)⁻¹ = primitive x / x ^ 2
    rw [hdx, hpx]
    field_simp [hx.1.ne', hinv.1.ne']

private theorem complementaryMomentBounds {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {a b l u : ℝ} (hab : a ≤ b) (hl : l ≤ a) (hu : b ≤ u) :
    l * (∫ x in a..b, f x) ≤ (∫ x in a..b, x * f x) ∧
    (∫ x in a..b, x * f x) ≤ u * (∫ x in a..b, f x) := by
  have hm : Continuous (fun x => x * f x) := continuous_id.mul hf
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
      ((continuous_const.mul hf).intervalIntegrable a b) (hm.intervalIntegrable a b)
    intro x hx
    exact mul_le_mul_of_nonneg_right (hl.trans hx.1) (hn x)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
      (hm.intervalIntegrable a b) ((continuous_const.mul hf).intervalIntegrable a b)
    intro x hx
    exact mul_le_mul_of_nonneg_right (hx.2.trans hu) (hn x)

private theorem complementaryCubicOfMass {f p q : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hm : ∀ s ∈ Ioo (0 : ℝ) (1/4),
      0 < p s ∧ 0 < q s ∧ p s + q s = s ∧
      (∫ x in (-1 : ℝ)..(-1 + p s), f x) = s^2/8 ∧
      (∫ x in (0 : ℝ)..q s, f x) = s^2/8) :
    let C := densityCap hf
    let B := ∫ x in (0 : ℝ)..1, f x
    let M := ∫ x in (0 : ℝ)..1, x * f x
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    let Q := fun b : ℝ => H 1 + M * (b - 1) + B / 4 * (b ^ 2 - 1)
    (∀ b ∈ Ico (1 : ℝ) 2, H b = Q b) ∧
    Tendsto (fun s : ℝ => (H (1 - s) - Q (1 - s)) / s ^ 3)
      (𝓝[>] 0) (𝓝 (1/24)) := by
  let C := densityCap hf
  let B := ∫ x in (0 : ℝ)..1, f x
  let M := ∫ x in (0 : ℝ)..1, x * f x
  let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
  let Q := fun b : ℝ => H 1 + M * (b - 1) + B / 4 * (b ^ 2 - 1)
  change (∀ b ∈ Ico (1 : ℝ) 2, H b = Q b) ∧
    Tendsto (fun s : ℝ => (H (1 - s) - Q (1 - s)) / s ^ 3)
      (𝓝[>] 0) (𝓝 (1/24))
  have hQD (b : ℝ) : HasDerivAt Q (M + B * b / 2) b := by
    have h := hasDerivAt_id b
    convert (((h.sub_const 1).const_mul M).const_add (H 1)).add
      (((h.pow 2).sub_const 1).const_mul (B / 4)) using 1
    · rfl
    · norm_num [id]
      ring
  have hFixed {b : ℝ} (hb : b ∈ Ico 1 2) :
      HasDerivAt H (M + B * b / 2) b := by
    have hs : -b ≤ (-1 : ℝ) := by linarith [hb.1]
    have hb' : b ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hb.1], hb.2⟩
    have hMass : (∫ x in (-1 : ℝ)..max (-1) (-b), f x) +
        (∫ x in (0 : ℝ)..1, f x) = B := by
      simp [max_eq_left hs, B]
    have h := derivativeAtClippedTails hf (fun x _ => hn x) (R := 0) (L := -b)
      (by norm_num) (by linarith) hb' (by ring) hMass
    simpa [max_eq_left hs, H, C, M] using h
  have hMatch : ∀ b ∈ Ico (1 : ℝ) 2, H b = Q b := by
    intro b hb
    let G := fun x => H x - Q x
    have hD (x : ℝ) (hx : x ∈ Icc 1 b) : HasDerivAt G 0 x := by
      have h := (hFixed ⟨hx.1, hx.2.trans_lt hb.2⟩).sub (hQD x)
      change HasDerivAt G _ x at h
      simpa only [sub_self] using h
    have hc : ContinuousOn G (Icc 1 b) :=
      fun x hx => (hD x hx).continuousAt.continuousWithinAt
    have hconst := constant_of_has_deriv_right_zero hc
      (fun x hx => (hD x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) b ⟨hb.1, le_rfl⟩
    simpa [G, Q, sub_eq_zero] using hconst
  refine ⟨hMatch, ?_⟩
  let g := fun s : ℝ => H (1 - s) - Q (1 - s)
  let dg := fun s : ℝ =>
    (∫ x in (0 : ℝ)..q s, x * f x) -
      (∫ x in (-1 : ℝ)..(-1 + p s), x * f x)
  have hMoment : Continuous (fun x => x * f x) := continuous_id.mul hf
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1/4) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt g (dg s) s := by
    filter_upwards [hsmall] with s hs
    obtain ⟨hp, hq, hsum, hleftMass, hrightMass⟩ := hm s hs
    have hR : q s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    have hOrder : -1 + p s < q s := by linarith [hs.2]
    have hb : 1 - s ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hMass : (∫ x in (-1 : ℝ)..max (-1) (-1 + p s), f x) +
        (∫ x in q s..(1 : ℝ), f x) = B := by
      rw [max_eq_right (by linarith), hleftMass, ← hrightMass]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (q s)) (hf.intervalIntegrable (q s) 1)
    have h := derivativeAtClippedTails hf (fun x _ => hn x)
      (L := -1 + p s) (R := q s) hR hOrder hb (by linarith) hMass
    rw [max_eq_right (by linarith)] at h
    have hMom := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hMoment.intervalIntegrable 0 (q s)) (hMoment.intervalIntegrable (q s) 1)
    have hi := (hasDerivAt_id s).const_sub 1
    convert (h.comp s hi).sub ((hQD (1 - s)).comp s hi) using 1
    · rfl
    · dsimp [dg, M]
      linarith
  have hG0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hb := (hFixed (b := 1) (by norm_num)).continuousAt
    have hq := (hQD 1).continuousAt
    have hi : ContinuousAt (fun s : ℝ => 1 - s) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have hb' : ContinuousAt H ((fun s : ℝ => 1 - s) 0) := by simpa using hb
    have hq' : ContinuousAt Q ((fun s : ℝ => 1 - s) 0) := by simpa using hq
    have hc : ContinuousAt g 0 := (hb'.comp hi).sub (hq'.comp hi)
    have hz : g 0 = 0 := by simp [g, Q]
    simpa only [hz] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s :=
    Eventually.of_forall fun s => by
      have h := (hasDerivAt_id s).pow 3
      change HasDerivAt (fun x : ℝ => x ^ 3) _ s at h
      simpa using h
  have hdne : ∀ᶠ s in 𝓝[>] (0 : ℝ), 3 * s ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs.ne')
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun s : ℝ => s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using hs0.pow 3
  change Tendsto (fun s : ℝ => g s / s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 24))
  apply HasDerivAt.lhopital_zero_nhdsGT hg hd hdne hG0 hy
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hlo : Tendsto (fun s : ℝ => (1 - s) / 24) (𝓝[>] (0 : ℝ)) (𝓝 (1/24)) := by
    simpa using (hone.sub hs0).div_const 24
  have hhi : Tendsto (fun s : ℝ => (1 + s) / 24) (𝓝[>] (0 : ℝ)) (𝓝 (1/24)) := by
    simpa using (hone.add hs0).div_const 24
  have hBounds : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (1-s)/24 ≤ dg s / (3*s^2) ∧ dg s / (3*s^2) ≤ (1+s)/24 := by
    filter_upwards [hsmall] with s hs
    obtain ⟨hp, hq, hsum, hleftMass, hrightMass⟩ := hm s hs
    have hL := complementaryMomentBounds hf hn
      (a := -1) (b := -1 + p s) (l := -1) (u := -1 + s)
      (by linarith) le_rfl (by linarith)
    have hR := complementaryMomentBounds hf hn
      (a := 0) (b := q s) (l := 0) (u := s)
      hq.le le_rfl (by linarith)
    rw [hleftMass] at hL
    rw [hrightMass] at hR
    have hpos : 0 < 3 * s ^ 2 := mul_pos (by norm_num) (pow_pos hs.1 _)
    constructor
    · apply (le_div_iff₀ hpos).2
      dsimp only [dg]
      linarith [hL.2, hR.1]
    · apply (div_le_iff₀ hpos).2
      dsimp only [dg]
      linarith [hL.1, hR.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

private noncomputable def complementaryShift (a s : ℝ) : ℝ :=
  s / 2 + a * (s ^ 2 * Real.sin s⁻¹)

private noncomputable def complementarySpeed (a s : ℝ) : ℝ :=
  1 / 2 + a * (2 * s * Real.sin s⁻¹ - Real.cos s⁻¹)

private theorem cutoffWeightedSin_tendsto_zero {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun s : ℝ => s ^ k * Real.sin s⁻¹) (𝓝 0) (𝓝 0) := by
  have hpow : Tendsto (fun s : ℝ => |s| ^ k) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => |s| ^ k) := continuous_abs.pow k
    simpa [zero_pow hk] using h.tendsto 0
  apply squeeze_zero_norm (fun s => ?_) hpow
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_sin_le_one _)

private theorem continuous_complementaryShift (a : ℝ) : Continuous (complementaryShift a) := by
  have h : Continuous (fun s : ℝ => s ^ 2 * Real.sin s⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : s = 0
    · subst s
      simpa [ContinuousAt] using cutoffWeightedSin_tendsto_zero (k := 2) (by decide)
    · exact (continuousAt_id.pow 2).mul (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hs))
  exact (continuous_id.div_const 2).add (continuous_const.mul h)

private theorem complementaryShift_zero (a : ℝ) : complementaryShift a 0 = 0 := by
  simp [complementaryShift]

private theorem complementaryShift_hasDerivAt (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (complementaryShift a) (complementarySpeed a s) s := by
  have h := ((hasDerivAt_id s).pow 2).mul (hasDerivAt_inv hs).sin
  change HasDerivAt (fun t : ℝ => t ^ 2 * Real.sin t⁻¹) _ s at h
  have h' : HasDerivAt (fun t : ℝ => t ^ 2 * Real.sin t⁻¹)
      (2 * s * Real.sin s⁻¹ - Real.cos s⁻¹) s := by
    convert h using 1
    norm_num [id]
    field_simp [hs]
    ring
  exact ((hasDerivAt_id s).div_const 2).add (h'.const_mul a)

private theorem continuousOn_complementarySpeed (a : ℝ) :
    ContinuousOn (complementarySpeed a) (Ioc 0 (1 / 4)) := by
  intro s hs
  have hs' : s ≠ 0 := hs.1.ne'
  apply ContinuousAt.continuousWithinAt
  have hinv := continuousAt_inv₀ hs'
  unfold complementarySpeed
  fun_prop

private theorem complementarySpeed_lower {a s : ℝ} (ha : |a| ≤ 1 / 16)
    (hs : s ∈ Ioc 0 (1 / 4)) : 1 / 4 ≤ complementarySpeed a s := by
  have hs0 : 0 ≤ s := hs.1.le
  have hsin : |2 * s * Real.sin s⁻¹| ≤ 2 * s := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hinner : |2 * s * Real.sin s⁻¹ - Real.cos s⁻¹| ≤ 3 / 2 := by
    calc
      _ ≤ |2 * s * Real.sin s⁻¹| + |Real.cos s⁻¹| := abs_sub _ _
      _ ≤ 2 * s + 1 := add_le_add hsin (Real.abs_cos_le_one _)
      _ ≤ _ := by linarith [hs.2]
  have hcontrol : |a * (2 * s * Real.sin s⁻¹ - Real.cos s⁻¹)| ≤ (1 / 16 : ℝ) * (3 / 2) := by
    rw [abs_mul]
    exact mul_le_mul ha hinner (abs_nonneg _) (by norm_num)
  unfold complementarySpeed
  linarith [(abs_le.mp hcontrol).1]

private theorem strictMonoOn_complementaryShift {a : ℝ} (ha : |a| ≤ 1 / 16) :
    StrictMonoOn (complementaryShift a) (Icc 0 (1 / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_complementaryShift a).continuousOn
  intro s hs
  rw [interior_Icc] at hs
  rw [(complementaryShift_hasDerivAt a hs.1.ne').deriv]
  exact lt_of_lt_of_le (by norm_num) (complementarySpeed_lower ha ⟨hs.1, hs.2.le⟩)

private theorem complementaryShift_rate (a : ℝ) :
    Tendsto (fun s : ℝ => complementaryShift a s / s) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (cutoffWeightedSin_tendsto_zero (k := 1) (by decide)).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (h.const_mul a)
  simp only [mul_zero, add_zero, pow_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 0 := (mem_Ioi.mp hs).ne'
  unfold complementaryShift
  field_simp [hn]

private theorem complementaryShift_add (a s : ℝ) :
    complementaryShift (-a) s + complementaryShift a s = s := by
  unfold complementaryShift
  ring

private theorem complementarySpeed_add (a s : ℝ) :
    complementarySpeed (-a) s + complementarySpeed a s = 1 := by
  unfold complementarySpeed
  ring

private theorem oneSixteenth_abs : |(1 / 16 : ℝ)| ≤ 1 / 16 := by norm_num

private theorem negOneSixteenth_abs : |(-(1 / 16) : ℝ)| ≤ 1 / 16 := by norm_num

private theorem complementaryShift_pos {a s : ℝ} (ha : |a| ≤ 1 / 16)
    (hs : s ∈ Ioc 0 (1 / 4)) : 0 < complementaryShift a s := by
  simpa only [complementaryShift_zero] using
    strictMonoOn_complementaryShift ha
      ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩ hs.1

private theorem complementaryShift_le_end {a s : ℝ} (ha : |a| ≤ 1 / 16)
    (hs : s ∈ Ioc 0 (1 / 4)) :
    complementaryShift a s ≤ complementaryShift a (1 / 4) :=
  (strictMonoOn_complementaryShift ha).monotoneOn
    ⟨hs.1.le, hs.2⟩ ⟨by norm_num, le_rfl⟩ hs.2

private noncomputable def complementaryPhase (swap : Bool) (n : ℕ) : ℝ :=
  ((if swap then Real.pi else 0) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹

private theorem complementaryPhase_mem (swap : Bool) (n : ℕ) :
    complementaryPhase swap n ∈ Ioo (0 : ℝ) (1 / 4) := by
  have ha : 0 ≤ (if swap then Real.pi else 0) := by split <;> positivity
  have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hπ := Real.pi_gt_three
  have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * Real.pi by positivity)
  have hden : 4 < (if swap then Real.pi else 0) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    linarith
  constructor
  · exact inv_pos.mpr (by linarith)
  · unfold complementaryPhase
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hden

private theorem complementaryPhase_tendsto (swap : Bool) :
    Tendsto (complementaryPhase swap) atTop (𝓝[>] 0) := by
  have ha : 0 ≤ (if swap then Real.pi else 0) := by split <;> positivity
  have hCast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast Nat.le_succ n
  have hMul := hCast.atTop_mul_const (show 0 < 2 * Real.pi by positivity)
  have hden : Tendsto (fun n : ℕ => (if swap then Real.pi else 0) +
      ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left ha) hMul
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_inv_atTop_zero.comp hden, Eventually.of_forall fun n =>
    (complementaryPhase_mem swap n).1⟩

private theorem complementaryPhase_sin (swap : Bool) (n : ℕ) :
    Real.sin (complementaryPhase swap n)⁻¹ = 0 := by
  unfold complementaryPhase
  rw [inv_inv, Real.sin_add_nat_mul_two_pi]
  cases swap <;> simp

private theorem complementaryPhase_cos (swap : Bool) (n : ℕ) :
    Real.cos (complementaryPhase swap n)⁻¹ = if swap then -1 else 1 := by
  unfold complementaryPhase
  rw [inv_inv, Real.cos_add_nat_mul_two_pi]
  cases swap <;> simp

private theorem complementary_phase_identity (swap : Bool) (n : ℕ) :
    let s := complementaryPhase swap n
    let a : ℝ := 1 / 16
    (s / 4 / complementarySpeed (-a) s) / complementaryShift (-a) s =
        (if swap then 8 / 7 else 8 / 9) ∧
      (s / 4 / complementarySpeed a s) / complementaryShift a s =
        (if swap then 8 / 9 else 8 / 7) := by
  have hp := (complementaryPhase_mem swap n).1
  have hn : complementaryPhase swap n ≠ 0 := hp.ne'
  dsimp only
  unfold complementarySpeed complementaryShift
  rw [complementaryPhase_sin, complementaryPhase_cos]
  cases swap <;> constructor <;> simp <;> field_simp [hn] <;> ring

private noncomputable def complementaryCap (gL gR : ℝ → ℝ) (edge x : ℝ) : ℝ :=
  max 0 (min 1 (-x / (1 - edge))) * gL (x + 1) + gR x

private theorem continuous_complementaryCap {gL gR : ℝ → ℝ} (hL : Continuous gL)
    (hR : Continuous gR) (edge : ℝ) :
    Continuous (complementaryCap gL gR edge) := by
  unfold complementaryCap
  exact ((continuous_const.max (continuous_const.min (continuous_neg.div_const _))).mul
    (hL.comp (continuous_id.add continuous_const))).add hR

private theorem complementaryCap_nonneg {gL gR : ℝ → ℝ} (hL : ∀ x, 0 ≤ gL x)
    (hR : ∀ x, 0 ≤ gR x) (edge x : ℝ) :
    0 ≤ complementaryCap gL gR edge x :=
  add_nonneg (mul_nonneg (le_max_left _ _) (hL _)) (hR _)

private theorem complementaryCap_left {gL gR : ℝ → ℝ} (hR : ∀ x ≤ 0, gR x = 0)
    {edge t : ℝ} (he : edge < 1) (ht : t ≤ edge) :
    complementaryCap gL gR edge (-1 + t) = gL t := by
  have hfactor : 1 ≤ -(-1 + t) / (1 - edge) := by
    rw [le_div_iff₀ (sub_pos.mpr he)]
    linarith
  unfold complementaryCap
  rw [min_eq_left hfactor, max_eq_right zero_le_one, one_mul,
    hR (-1 + t) (by linarith), add_zero, show -1 + t + 1 = t by ring]

private theorem complementaryCap_right {gL gR : ℝ → ℝ} {edge t : ℝ}
    (he : edge < 1) (ht : 0 ≤ t) :
    complementaryCap gL gR edge t = gR t := by
  have hfactor : -t / (1 - edge) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sub_nonneg.mpr he.le)
  unfold complementaryCap
  rw [max_eq_left ((min_le_right _ _).trans hfactor), zero_mul, zero_add]

private theorem complementaryCap_left_primitive {gL gR : ℝ → ℝ} (hR : ∀ x ≤ 0, gR x = 0)
    {edge t : ℝ} (he : edge < 1) (ht : t ∈ Icc 0 edge) :
    (∫ x in (-1 : ℝ)..(-1 + t), complementaryCap gL gR edge x) =
      ∫ x in (0 : ℝ)..t, gL x := by
  rw [show -1 + t = t - 1 by ring, show (-1 : ℝ) = 0 - 1 by ring,
    ← intervalIntegral.integral_comp_sub_right (f := complementaryCap gL gR edge)
      (a := 0) (b := t)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  change complementaryCap gL gR edge (x - 1) = gL x
  rw [show x - 1 = -1 + x by ring, complementaryCap_left hR he (hx.2.trans ht.2)]

private theorem complementaryCap_right_primitive {gL gR : ℝ → ℝ} {edge t : ℝ}
    (he : edge < 1) (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..t, complementaryCap gL gR edge x) = ∫ x in (0 : ℝ)..t, gR x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact complementaryCap_right he hx.1

private theorem complementaryHarmonic {m v w : ℝ}
    (hm : 0 < m) (hv : 0 < v) (hw : 0 < w) (hvw : v + w = 1) :
    (m / v) * (m / w) / (m / v + m / w) = m := by
  have hs : m / v + m / w = m / (v * w) := by
    rw [div_add_div _ _ hv.ne' hw.ne']
    rw [show m * w + v * m = m by linear_combination m * hvw]
  rw [hs, div_mul_div_comm]
  field_simp [hm.ne', hv.ne', hw.ne']

private theorem complementaryCurvatureOfReadouts {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {s p q v w : ℝ} (hs : s ∈ Ioo 0 (1 / 4))
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = s)
    (hL : (∫ x in (-1 : ℝ)..(-1 + p), f x) = s ^ 2 / 8)
    (hR : (∫ x in (0 : ℝ)..q, f x) = s ^ 2 / 8)
    (hv : 0 < v) (hw : 0 < w) (hvw : v + w = 1)
    (hfL : f (-1 + p) = (s / 4) / v) (hfR : f q = (s / 4) / w) :
    let C := densityCap hf
    let B := ∫ x in (0 : ℝ)..1, f x
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    (C : Measure ℝ).real (Ico (-1) (-1 + p) ∪ Ioc q 1) = B ∧
      HasDerivAt (deriv H) (B / 2 + (1 + q - p) * s / 4) (1 - s) := by
  let C := densityCap hf
  let B := ∫ x in (0 : ℝ)..1, f x
  have hR' : q < 1 := by linarith [hp, hs.2]
  have hOrder : -1 + p < q := by linarith [hs.2]
  have hLeft : -1 < -1 + p := by linarith
  have hfRpos : 0 < f q := by
    rw [hfR]
    exact div_pos (div_pos hs.1 (by norm_num)) hw
  have hcenter : (-1 + p) + q = -(1 - s) := by linarith
  have hMass : (C : Measure ℝ).real (Ico (-1) (-1 + p) ∪ Ioc q 1) = B := by
    rw [(tail_readouts hf (fun x _ => hn x) hLeft.le hOrder.le hR'.le).1, hL, ← hR]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 q) (hf.intervalIntegrable q 1)
  obtain ⟨_, _, _, _, _, _, _, hd⟩ :=
    interiorCurvatureNonneg hf hn hLeft hOrder hR' hfRpos hcenter hMass
  have hh : f (-1 + p) * f q / (f (-1 + p) + f q) = s / 4 := by
    rw [hfL, hfR]
    exact complementaryHarmonic (div_pos hs.1 (by norm_num)) hv hw hvw
  refine ⟨hMass, ?_⟩
  convert hd using 1
  calc
    _ = B / 2 + (q - (-1 + p)) * (s / 4) := by ring
    _ = B / 2 + (q - (-1 + p)) * (f (-1 + p) * f q / (f (-1 + p) + f q)) := by rw [hh]
    _ = _ := by ring

private noncomputable def complementaryLeft (s : ℝ) : ℝ :=
  complementaryShift (-(1 / 16)) s

private noncomputable def complementaryRight (s : ℝ) : ℝ :=
  complementaryShift (1 / 16) s

private theorem complementary_cap_readings {gL gR : ℝ → ℝ}
    (hRz : ∀ x ≤ 0, gR x = 0)
    (hL : ∀ s ∈ Ioc (0 : ℝ) (1 / 4),
      gL (complementaryLeft s) = (s / 4) / complementarySpeed (-(1 / 16)) s ∧
      (∫ x in (0 : ℝ)..complementaryLeft s, gL x) = s ^ 2 / 8)
    (hR : ∀ s ∈ Ioc (0 : ℝ) (1 / 4),
      gR (complementaryRight s) = (s / 4) / complementarySpeed (1 / 16) s ∧
      (∫ x in (0 : ℝ)..complementaryRight s, gR x) = s ^ 2 / 8)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 4)) :
    let f := complementaryCap gL gR (complementaryLeft (1 / 4))
    (∫ x in (-1 : ℝ)..(-1 + complementaryLeft s), f x) = s ^ 2 / 8 ∧
      (∫ x in (0 : ℝ)..complementaryRight s, f x) = s ^ 2 / 8 ∧
      f (-1 + complementaryLeft s) = (s / 4) / complementarySpeed (-(1 / 16)) s ∧
      f (complementaryRight s) = (s / 4) / complementarySpeed (1 / 16) s := by
  let edge := complementaryLeft (1 / 4)
  have hQuarter : (1 / 4 : ℝ) ∈ Ioc 0 (1 / 4) := ⟨by norm_num, le_rfl⟩
  have he : edge < 1 := by
    have hr := complementaryShift_pos oneSixteenth_abs hQuarter
    have hadd := complementaryShift_add (1 / 16) (1 / 4)
    change edge + complementaryShift (1 / 16) (1 / 4) = 1 / 4 at hadd
    linarith
  have hl0 : 0 ≤ complementaryLeft s := (complementaryShift_pos negOneSixteenth_abs hs).le
  have hr0 : 0 ≤ complementaryRight s := (complementaryShift_pos oneSixteenth_abs hs).le
  have hlEnd : complementaryLeft s ≤ edge :=
    complementaryShift_le_end negOneSixteenth_abs hs
  exact ⟨(complementaryCap_left_primitive hRz he ⟨hl0, hlEnd⟩).trans (hL s hs).2,
    (complementaryCap_right_primitive he hr0).trans (hR s hs).2,
    (complementaryCap_left hRz he hlEnd).trans (hL s hs).1,
    (complementaryCap_right he hr0).trans (hR s hs).1⟩

private theorem complementaryCap_primitive_limits {gL gR : ℝ → ℝ}
    (hRz : ∀ x ≤ 0, gR x = 0) {edge : ℝ} (hEdge : edge ∈ Ioo 0 1)
    (hL : Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, gL x) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)))
    (hR : Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, gR x) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2))) :
    Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), complementaryCap gL gR edge x) /
      t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, complementaryCap gL gR edge x) /
      t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  constructor
  · apply hL.congr'
    filter_upwards [Ioo_mem_nhdsGT hEdge.1] with t ht
    rw [complementaryCap_left_primitive hRz hEdge.2 ⟨ht.1.le, ht.2.le⟩]
  · apply hR.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [complementaryCap_right_primitive hEdge.2 (mem_Ioi.mp ht).le]

private theorem complementaryNormalizedCurvature_limit
    {H : ℝ → ℝ} {B : ℝ}
    (h : ∀ s ∈ Ioo (0 : ℝ) (1 / 4),
      HasDerivAt (deriv H) (B / 2 + s * (1 / 4 + s ^ 2 * Real.sin s⁻¹ / 32)) (1 - s)) :
    Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hz := (cutoffWeightedSin_tendsto_zero (k := 2) (by decide)).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hr := (tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hz.div_const 32)
  rw [zero_div, add_zero] at hr
  apply hr.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
  rw [(h s hs).deriv]
  field_simp [hs.1.ne']
  ring

private theorem complementaryPhase_shift_tendsto {a : ℝ} (ha : |a| ≤ 1 / 16) (swap : Bool) :
    Tendsto (fun n => complementaryShift a (complementaryPhase swap n)) atTop (𝓝[>] 0) := by
  have h := tendsto_nhdsWithin_iff.mp (complementaryPhase_tendsto swap)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have hc : ContinuousAt (complementaryShift a) 0 := (continuous_complementaryShift a).continuousAt
    simpa only [Function.comp_def, complementaryShift_zero] using hc.tendsto.comp h.1
  · exact complementaryShift_pos ha
      ⟨(complementaryPhase_mem swap n).1, (complementaryPhase_mem swap n).2.le⟩

private theorem complementaryPhase_readings {f : ℝ → ℝ}
    (readL : ∀ s ∈ Ioc (0 : ℝ) (1 / 4),
      f (-1 + complementaryLeft s) = (s / 4) / complementarySpeed (-(1 / 16)) s)
    (readR : ∀ s ∈ Ioc (0 : ℝ) (1 / 4),
      f (complementaryRight s) = (s / 4) / complementarySpeed (1 / 16) s)
    (swap : Bool) :
    Tendsto (fun n => f (-1 + complementaryLeft (complementaryPhase swap n)) /
      complementaryLeft (complementaryPhase swap n)) atTop (𝓝 (if swap then 8 / 7 else 8 / 9)) ∧
    Tendsto (fun n => f (complementaryRight (complementaryPhase swap n)) /
      complementaryRight (complementaryPhase swap n)) atTop (𝓝 (if swap then 8 / 9 else 8 / 7)) := by
  have hmem (n : ℕ) : complementaryPhase swap n ∈ Ioc 0 (1 / 4) :=
    ⟨(complementaryPhase_mem swap n).1, (complementaryPhase_mem swap n).2.le⟩
  constructor
  · apply tendsto_const_nhds.congr
    intro n
    rw [readL _ (hmem n)]
    exact (complementary_phase_identity swap n).1.symm
  · apply tendsto_const_nhds.congr
    intro n
    rw [readR _ (hmem n)]
    exact (complementary_phase_identity swap n).2.symm

private noncomputable def complementaryIncomingProfile (a : ℝ) (ha : |a| ≤ 1 / 16) :
    {g : ℝ → ℝ // Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x ≤ 0, g x = 0) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 4),
        g (complementaryShift a s) = (s / 4) / complementarySpeed a s ∧
        (∫ x in (0 : ℝ)..complementaryShift a s, g x) = s ^ 2 / 8) ∧
      Tendsto (fun x : ℝ => (∫ t in (0 : ℝ)..x, g t) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2))} := by
  let h := complementaryProfileOfChart (continuous_complementaryShift a).continuousOn
    (complementaryShift_zero a) (strictMonoOn_complementaryShift ha)
    (continuousOn_complementarySpeed a) (fun _ hs => complementarySpeed_lower ha hs)
    (fun _ hs => complementaryShift_hasDerivAt a hs.1.ne') (complementaryShift_rate a)
  exact ⟨h.choose, h.choose_spec⟩

/-- A continuous density assembled from opposite cutoff charts at amplitude 1/16. -/
noncomputable def complementaryCutoffDensity : ℝ → ℝ :=
  complementaryCap (complementaryIncomingProfile (-(1 / 16)) negOneSixteenth_abs)
    (complementaryIncomingProfile (1 / 16) oneSixteenth_abs) (complementaryLeft (1 / 4))

/-- Complementary inverse cutoff displacements realize two different pointwise phase limits
on each side, with a convergent normalized curvature excess for the actual envelope. -/
theorem quadratic_cutoff_complementary_densities_allow_stable_curvature :
    let displacement := fun (a s : ℝ) => s / 2 + a * (s ^ 2 * Real.sin s⁻¹)
    let p := displacement (-(1 / 16))
    let q := displacement (1 / 16)
    let phase := fun (swap : Bool) (n : ℕ) =>
      ((if swap then Real.pi else 0) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹
    let f := complementaryCutoffDensity
    ∃ hf : Continuous f, (∀ x, 0 ≤ f x) ∧
      let C := densityCap hf
      let B := ∫ x in (0 : ℝ)..1, f x
      let M := ∫ x in (0 : ℝ)..1, x * f x
      let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
      let Q := fun b : ℝ => H 1 + M * (b - 1) + B / 4 * (b ^ 2 - 1)
      (C : Measure ℝ).real (Ioc 0 1) = B ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      (∀ s ∈ Ioo (0 : ℝ) (1 / 4),
        (∫ x in (-1 : ℝ)..(-1 + p s), f x) = s ^ 2 / 8 ∧
        (∫ x in (0 : ℝ)..q s, f x) = s ^ 2 / 8 ∧
        (C : Measure ℝ).real (Ico (-1) (-1 + p s) ∪ Ioc (q s) 1) = B ∧
        HasDerivAt (deriv H) (B / 2 + s * (1 / 4 + s ^ 2 * Real.sin s⁻¹ / 32)) (1 - s)) ∧
      (∀ b ∈ Ico (1 : ℝ) 2, H b = Q b) ∧
      Tendsto (fun s : ℝ => (H (1 - s) - Q (1 - s)) / s ^ 3) (𝓝[>] 0) (𝓝 (1 / 24)) ∧
      Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      (∀ swap : Bool,
        Tendsto (fun n => f (-1 + p (phase swap n)) / p (phase swap n))
          atTop (𝓝 (if swap then 8 / 7 else 8 / 9)) ∧
        Tendsto (fun n => f (q (phase swap n)) / q (phase swap n))
          atTop (𝓝 (if swap then 8 / 9 else 8 / 7))) ∧
      (¬ ∃ l : ℝ, Tendsto (fun t : ℝ => f (-1 + t) / t) (𝓝[>] 0) (𝓝 l)) ∧
      (¬ ∃ l : ℝ, Tendsto (fun t : ℝ => f t / t) (𝓝[>] 0) (𝓝 l)) := by
  let gL := complementaryIncomingProfile (-(1 / 16)) negOneSixteenth_abs
  let gR := complementaryIncomingProfile (1 / 16) oneSixteenth_abs
  obtain ⟨hgL, hnL, _, hmL, hpL⟩ := gL.property
  obtain ⟨hgR, hnR, hzR, hmR, hpR⟩ := gR.property
  let edge := complementaryLeft (1 / 4)
  let f := complementaryCutoffDensity
  have hf : Continuous f := continuous_complementaryCap hgL hgR edge
  have hn : ∀ x, 0 ≤ f x := complementaryCap_nonneg hnL hnR edge
  let C := densityCap hf
  let B := ∫ x in (0 : ℝ)..1, f x
  let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
  have hBudget : (C : Measure ℝ).real (Ioc 0 1) = B := by
    have h := (tail_readouts hf (fun x _ => hn x)
      (L := -1) (R := 0) le_rfl (by norm_num) (by norm_num)).1
    simpa [C, B] using h
  have hQuarter : (1 / 4 : ℝ) ∈ Ioc 0 (1 / 4) := ⟨by norm_num, le_rfl⟩
  have he : edge ∈ Ioo 0 1 := by
    refine ⟨complementaryShift_pos negOneSixteenth_abs hQuarter, ?_⟩
    have hRight := complementaryShift_pos oneSixteenth_abs hQuarter
    have hsum := complementaryShift_add (1 / 16) (1 / 4)
    change edge + complementaryShift (1 / 16) (1 / 4) = 1 / 4 at hsum
    linarith
  have hPrim := complementaryCap_primitive_limits (gL := gL) hzR he hpL hpR
  have hObs s (hs : s ∈ Ioc (0 : ℝ) (1 / 4)) := complementary_cap_readings hzR hmL hmR hs
  have hBoth s (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) :
      0 < complementaryLeft s ∧ 0 < complementaryRight s ∧
      complementaryLeft s + complementaryRight s = s ∧
      (∫ x in (-1 : ℝ)..(-1 + complementaryLeft s), f x) = s ^ 2 / 8 ∧
      (∫ x in (0 : ℝ)..complementaryRight s, f x) = s ^ 2 / 8 := by
    have hs' : s ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hs.1, hs.2.le⟩
    obtain ⟨hL, hR, _, _⟩ := hObs s hs'
    exact ⟨complementaryShift_pos negOneSixteenth_abs hs',
      complementaryShift_pos oneSixteenth_abs hs', complementaryShift_add _ _, hL, hR⟩
  have hCurve s (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) :
      (C : Measure ℝ).real
        (Ico (-1) (-1 + complementaryLeft s) ∪ Ioc (complementaryRight s) 1) = B ∧
      HasDerivAt (deriv H) (B / 2 + s * (1 / 4 + s ^ 2 * Real.sin s⁻¹ / 32)) (1 - s) := by
    have hs' : s ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hs.1, hs.2.le⟩
    obtain ⟨hL, hR, hsum, hmL', hmR'⟩ := hBoth s hs
    obtain ⟨_, _, hreadL, hreadR⟩ := hObs s hs'
    have hv := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
      (complementarySpeed_lower negOneSixteenth_abs hs')
    have hw := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
      (complementarySpeed_lower oneSixteenth_abs hs')
    obtain ⟨hb, hd⟩ := complementaryCurvatureOfReadouts hf hn hs hL hR hsum hmL' hmR'
      hv hw (complementarySpeed_add _ _) hreadL hreadR
    refine ⟨hb, ?_⟩
    convert hd using 1
    unfold complementaryLeft complementaryRight complementaryShift
    ring
  have hCubic := complementaryCubicOfMass hf hn hBoth
  have hLim := complementaryNormalizedCurvature_limit (fun s hs => (hCurve s hs).2)
  have hPhase := complementaryPhase_readings
    (f := f) (fun s hs => (hObs s hs).2.2.1) (fun s hs => (hObs s hs).2.2.2)
  have hNotL : ¬ ∃ l : ℝ, Tendsto (fun t : ℝ => f (-1 + t) / t) (𝓝[>] 0) (𝓝 l) := by
    rintro ⟨l, hl⟩
    have h₀ := tendsto_nhds_unique (hl.comp (complementaryPhase_shift_tendsto negOneSixteenth_abs false))
      (hPhase false).1
    have h₁ := tendsto_nhds_unique (hl.comp (complementaryPhase_shift_tendsto negOneSixteenth_abs true))
      (hPhase true).1
    norm_num at h₀ h₁
    linarith
  have hNotR : ¬ ∃ l : ℝ, Tendsto (fun t : ℝ => f t / t) (𝓝[>] 0) (𝓝 l) := by
    rintro ⟨l, hl⟩
    have h₀ := tendsto_nhds_unique (hl.comp (complementaryPhase_shift_tendsto oneSixteenth_abs false))
      (hPhase false).2
    have h₁ := tendsto_nhds_unique (hl.comp (complementaryPhase_shift_tendsto oneSixteenth_abs true))
      (hPhase true).2
    norm_num at h₀ h₁
    linarith
  refine ⟨hf, hn, hBudget, hPrim.1, hPrim.2, ?_, hCubic.1, hCubic.2, hLim,
    hPhase, hNotL, hNotR⟩
  intro s hs
  obtain ⟨_, _, _, hmL', hmR'⟩ := hBoth s hs
  exact ⟨hmL', hmR', (hCurve s hs).1, (hCurve s hs).2⟩

end CostTransport.CutoffEnvelope
