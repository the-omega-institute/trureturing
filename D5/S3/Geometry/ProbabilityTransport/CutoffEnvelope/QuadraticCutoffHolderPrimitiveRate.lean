/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderPrimitiveRate
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderPrimitiveRate
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Determine ordinary curvature from a little-o primitive remainder at the Hölder scale. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Holder

/-! The incoming primitive estimates determine ordinary curvature for the quadratic cutoff. -/

open Asymptotics Filter Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem density_rate_of_holder_primitive {P g : ℝ → ℝ} {c α δ M : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hD : ∀ t ∈ Ioo 0 δ, HasDerivAt P (g t) t)
    (hHolder : ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ, |g x - g y| ≤ M * |x - y| ^ α)
    (hR : (fun t : ℝ => P t - c * t ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t ^ (1 + α⁻¹))) :
    Tendsto (fun t : ℝ => g t / t) (𝓝[>] 0) (𝓝 (2 * c)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let β := α⁻¹
  have hβ : 1 ≤ β := by
    dsimp [β]
    rw [← one_div, le_div_iff₀ hα, one_mul]
    exact hα1
  let k := min 1 (ε / (4 * (M + 2 * |c| + 1)))
  have hk0 : 0 < k := lt_min one_pos (div_pos hε (by positivity))
  have hk1 : k ≤ 1 := min_le_left _ _
  have hkε : k * (4 * (M + 2 * |c| + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let η := k ^ β
  have hη0 : 0 < η := Real.rpow_pos_of_pos hk0 _
  have hηk : η ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hk0 hk1 hβ
  have hη1 : η ≤ 1 := hηk.trans hk1
  have hηpow : η ^ α = k := by
    dsimp [η, β]
    rw [← Real.rpow_mul hk0.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  let h := fun t : ℝ => η * t ^ β
  let b := fun t : ℝ => t + h t
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min 1 (δ / 2)) :=
    Ioo_mem_nhdsGT (lt_min one_pos (by positivity))
  have hwindow {t : ℝ} (ht : t ∈ Ioo 0 (min 1 (δ / 2))) :
      0 < h t ∧ h t ≤ η * t ∧ b t ≤ 2 * t := by
    have hr : t ^ β ≤ t := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.le.trans (min_le_left _ _)) hβ
    have hh : h t ≤ η * t := mul_le_mul_of_nonneg_left hr hη0.le
    have hh' : h t ≤ t := hh.trans (mul_le_of_le_one_left ht.1.le hη1)
    exact ⟨mul_pos hη0 (Real.rpow_pos_of_pos ht.1 _), hh, by dsimp [b]; linarith⟩
  have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hupper : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero, id_eq] using
          (tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul (2 : ℝ)
      apply squeeze_zero' ?_ ?_ hupper
      · exact hsmall.mono fun t ht => add_nonneg ht.1.le (hwindow ht).1.le
      · exact hsmall.mono fun t ht => (hwindow ht).2.2
    · exact hsmall.mono fun t ht => add_pos ht.1 (hwindow ht).1
  let p := 1 + β
  have hp : 0 ≤ p := by dsimp [p]; linarith
  let κ := ε * η / (4 * (2 ^ p + 1))
  have hκ : 0 < κ := div_pos (mul_pos hε hη0) (by positivity)
  have hκeq : κ * (2 ^ p + 1) = ε * η / 4 := by
    dsimp [κ]
    field_simp
  let R := fun t : ℝ => P t - c * t ^ 2
  have hRD (t : ℝ) (ht : t ∈ Ioo 0 δ) : HasDerivAt R (g t - 2 * c * t) t := by
    have hd := ((hasDerivAt_id t).pow 2).const_mul c
    have hpoly : HasDerivAt (fun x : ℝ => c * x ^ 2) (2 * c * t) t := by
      convert hd using 1
      · rfl
      · simp [id]
        ring
    exact (hD t ht).sub hpoly
  have hrsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖R t‖ ≤ κ * ‖t ^ p‖ := hR.def hκ
  filter_upwards [hsmall, hrsmall, hb.eventually hrsmall] with t ht hRt hRb
  obtain ⟨hh0, hh, hbt⟩ := hwindow ht
  have ht0 := ht.1
  have hspan : t < b t := lt_add_of_pos_right t hh0
  have hb0 : 0 < b t := ht0.trans hspan
  have hbδ : b t < δ := by
    have hδt := ht.2.trans_le (min_le_right (1 : ℝ) (δ / 2))
    linarith
  have hsegment {x : ℝ} (hx : x ∈ Icc t (b t)) : x ∈ Ioo 0 δ :=
    ⟨ht0.trans_le hx.1, hx.2.trans_lt hbδ⟩
  obtain ⟨z, hz, hsec⟩ := exists_hasDerivAt_eq_slope R (fun x => g x - 2 * c * x) hspan
    (fun x hx => (hRD x (hsegment hx)).continuousAt.continuousWithinAt)
    (fun x hx => hRD x (hsegment (Ioo_subset_Icc_self hx)))
  have hsplit : b t - t = h t := by dsimp [b]; ring
  rw [hsplit] at hsec
  have hzt : 0 ≤ z - t := sub_nonneg.mpr hz.1.le
  have hzh : z - t ≤ h t := by linarith [hz.2.le, hsplit]
  have htd : t ∈ Icc 0 δ := ⟨ht0.le, hspan.le.trans hbδ.le⟩
  have hzd : z ∈ Icc 0 δ := ⟨ht0.le.trans hz.1.le, hz.2.le.trans hbδ.le⟩
  have hmod : |g t - g z| ≤ M * k * t := by
    have h1 := hHolder t htd z hzd
    rw [abs_sub_comm t z, abs_of_nonneg hzt] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hzt hzh hα.le) hM).trans_eq ?_)
    dsimp [h]
    rw [Real.mul_rpow hη0.le (Real.rpow_nonneg ht0.le _), hηpow, ← Real.rpow_mul ht0.le]
    simp only [β, inv_mul_cancel₀ hα.ne', Real.rpow_one, mul_assoc]
  have hpoly : |2 * c * (z - t)| ≤ 2 * |c| * k * t := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hzt]
    have hkt : z - t ≤ k * t := hzh.trans (hh.trans (mul_le_mul_of_nonneg_right hηk ht0.le))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hkt (by positivity : 0 ≤ 2 * |c|)
  have habs : |R (b t) - R t| ≤ κ * (2 ^ p + 1) * t ^ p := by
    have hpow : b t ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow hb0.le hbt hp
    have hL : |R (b t)| ≤ κ * (2 ^ p * t ^ p) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb0.le _)] at hRb
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
      exact hRb.trans (mul_le_mul_of_nonneg_left hpow hκ.le)
    have hU : |R t| ≤ κ * t ^ p := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)] using hRt
    calc
      |R (b t) - R t| ≤ |R (b t)| + |R t| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (R (b t)) 0 (R t)
      _ ≤ κ * (2 ^ p * t ^ p) + κ * t ^ p := add_le_add hL hU
      _ = _ := by ring
  have hrem : |g z - 2 * c * z| ≤ ε / 4 * t := by
    rw [hsec, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    refine habs.trans_eq ?_
    rw [hκeq]
    dsimp [p, h]
    rw [Real.rpow_add ht0, Real.rpow_one]
    ring
  rw [Real.dist_eq, show g t / t - 2 * c = (g t - 2 * c * t) / t by field_simp,
    abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  have hs : g t - 2 * c * t = (g t - g z) + ((g z - 2 * c * z) + 2 * c * (z - t)) := by ring
  rw [hs]
  refine (abs_add_le _ _).trans_lt ?_
  have hsum := add_le_add hmod ((abs_add_le _ _).trans (add_le_add hrem hpoly))
  refine hsum.trans_lt ?_
  have hbudget : (M + 2 * |c|) * k ≤ ε / 4 := by nlinarith [hk0.le]
  nlinarith [mul_le_mul_of_nonneg_right hbudget ht0.le]


open MeasureTheory

/-- A little-o primitive remainder at the critical Hölder scale gives the
pointwise incoming density rates and determines ordinary cutoff curvature. -/
theorem quadratic_cutoff_curvature_of_holder_primitive_remainder {f : ℝ → ℝ}
    (hclip : ContinuousOn (fun x => max (f x) 0) (Icc (-1 : ℝ) 1))
    {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {δ α ML MR cL cR : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (hL : ∀ x ∈ Icc 0 (min δ 1), ∀ y ∈ Icc 0 (min δ 1),
      |f (-1 + x) - f (-1 + y)| ≤ ML * |x - y| ^ α)
    (hR : ∀ x ∈ Icc 0 (min δ 1), ∀ y ∈ Icc 0 (min δ 1), |f x - f y| ≤ MR * |x - y| ^ α)
    (hPL : (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) - cL * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + α⁻¹)))
    (hPR : (fun t : ℝ => (∫ x in 0..t, f x) - cR * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + α⁻¹))) :
    let B := (C : Measure ℝ).real (Ioc 0 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    ContDiffAt ℝ 2 H 1 ∧ HasDerivAt (deriv H) (B / 2) 1 ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (1 - s) ∧
      DifferentiableAt ℝ (deriv H) (1 - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (cL ^ (-(2 : ℝ)⁻¹) + cR ^ (-(2 : ℝ)⁻¹)) ^ (-(2 : ℝ)))) := by
  dsimp only
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hzero : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hend : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  have hdist : 0 < |(0 : ℝ) - d| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (by linarith)) _
  have hconst {m u : ℝ} (hu : 0 ≤ u) (hbound : u ≤ m * |(0 : ℝ) - d| ^ α) : 0 ≤ m :=
    nonneg_of_mul_nonneg_left (hu.trans hbound) hdist
  have hML := hconst (abs_nonneg _) (hL 0 hzero d hend)
  have hMR := hconst (abs_nonneg _) (hR 0 hzero d hend)
  have holderContinuous {v : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
      (hv : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, |v x - v y| ≤ M * |x - y| ^ α) :
      ContinuousOn v (Icc 0 d) := by
    let K : ℝ≥0 := ⟨M, hM⟩
    have hcoe : (K : ℝ≥0∞) = ENNReal.ofReal M := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
      exact Subtype.ext (max_eq_left hM).symm
    have hmod : HolderOnWith K ⟨α, hα.le⟩ v (Icc 0 d) := by
      intro x hx y hy
      rw [edist_dist, edist_dist]
      change ENNReal.ofReal (dist (v x) (v y)) ≤
        (K : ℝ≥0∞) * (ENNReal.ofReal (dist x y)) ^ α
      rw [hcoe, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le, ← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq] using hv x hx y hy)
    exact hmod.continuousOn hα
  have hFTC {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 d))
      (t : ℝ) (ht : t ∈ Ioo 0 d) :
      HasDerivAt (fun u => ∫ x in 0..u, v x) (v t) t := by
    have hi : IntervalIntegrable v volume 0 t :=
      (hv.mono fun x hx => ⟨hx.1, hx.2.trans ht.2.le⟩).intervalIntegrable_of_Icc ht.1.le
    have hvAt (x : ℝ) (hx : x ∈ Ioo 0 d) : ContinuousAt v x :=
      (hv x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hm : StronglyMeasurableAtFilter v (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hvAt t ht
    exact intervalIntegral.integral_hasDerivAt_right hi hm (hvAt t ht)
  have hDL (t : ℝ) (ht : t ∈ Ioo 0 d) :
      HasDerivAt (fun u : ℝ => ∫ x in (-1 : ℝ)..(-1 + u), f x) (f (-1 + t)) t := by
    convert hFTC (holderContinuous hML hL) t ht using 1
    funext u
    simpa only [zero_add, add_comm] using
      (intervalIntegral.integral_comp_add_right f (-1 : ℝ) (a := 0) (b := u)).symm
  have hDR (t : ℝ) (ht : t ∈ Ioo 0 d) :
      HasDerivAt (fun u : ℝ => ∫ x in (0 : ℝ)..u, f x) (f t) t :=
    hFTC (holderContinuous hMR hR) t ht
  have hdenL := density_rate_of_holder_primitive hα hα1 hd hML hDL hL hPL
  have hdenR := density_rate_of_holder_primitive hα hα1 hd hMR hDR hR hPR
  let g := fun x : ℝ => max (f x) 0
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := hclip
  have hn (x : ℝ) : 0 ≤ g x := le_max_right _ _
  have hgDensity : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (g x)) := by
    rw [hC]
    congr 1
    funext x
    change ENNReal.ofReal (f x) = ENNReal.ofReal (max (f x) 0)
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have positive_part_rate {u : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
      (hu : Tendsto (fun t : ℝ => u t / t) (𝓝[>] (0 : ℝ)) (𝓝 (2 * c))) :
      Tendsto (fun t : ℝ => max (u t) 0 / t) (𝓝[>] (0 : ℝ)) (𝓝 (2 * c)) := by
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin, hu.eventually (Ioi_mem_nhds (by positivity : 0 < 2 * c))]
      with t (ht : 0 < t) (hpos : 0 < u t / t)
    rw [max_eq_left ((div_pos_iff_of_pos_right ht).mp hpos).le]
  have hpow (t : ℝ) : t ^ ((2 : ℝ) - 1) = t := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hdenL' : Tendsto (fun t : ℝ => g (-1 + t) / t ^ ((2 : ℝ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * cL)) := by
    simpa only [g, hpow] using positive_part_rate hcL hdenL
  have hdenR' : Tendsto (fun t : ℝ => g (0 + t) / t ^ ((2 : ℝ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * cR)) := by
    simpa only [g, zero_add, hpow] using positive_part_rate hcR hdenR
  have hr : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hSecond := quadratic_cutoff_boundary_curvature_power hg (fun x _ => hn x) hgDensity hr rfl
    (show 0 < 2 * cL by positivity) (show 0 < 2 * cR by positivity) hdenL' hdenR'
  dsimp only at hSecond
  simp only [sub_zero, max_self, ite_true, hpow, zero_add, one_mul,
    show 2 * cL / 2 = cL by ring, show 2 * cR / 2 = cR by ring] at hSecond
  have ht : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDensityZero : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hm := (positive_part_rate hcR hdenR).mul ht
    rw [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
    simp only [g, id_eq, div_mul_cancel₀ _ htpos.ne']
  have hgzero : g 0 = 0 := tendsto_nhds_unique
    (((hg 0 ⟨by norm_num, by norm_num⟩).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds)
    hDensityZero
  have hAnchor := quadratic_cutoff_boundary_smoothness hg (fun x _ => hn x) hgDensity hr rfl
  dsimp only at hAnchor
  simp only [sub_zero, hgzero, mul_zero] at hAnchor
  refine ⟨hAnchor.1.mpr True.intro, hAnchor.2 True.intro, ?_, hSecond.2⟩
  have harg : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero, id_eq] using ht.const_sub (1 : ℝ)
  have hSmooth := (hAnchor.1.mpr True.intro).eventually (by norm_num)
  filter_upwards [harg.eventually hSmooth, hSecond.1] with s hs h2
  exact ⟨hs.differentiableAt (by norm_num), h2⟩

end CostTransport.CutoffEnvelope
