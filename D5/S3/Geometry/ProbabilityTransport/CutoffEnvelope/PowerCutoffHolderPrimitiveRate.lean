/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderPrimitiveRate
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderPrimitiveRate
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Recover power density rates and cutoff curvature from Hölder primitive errors. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Holder

/-! Power primitive estimates yield density rates and ordinary curvature at matched cutoffs. -/

open Asymptotics Filter Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

theorem density_rate_of_holder_power_primitive {P g : ℝ → ℝ} {c α δ M p : ℝ}
    (hpα : 1 + α ≤ p)
    (hα : 0 < α) (hδ : 0 < δ)
    (hD : ∀ t ∈ Ioo 0 δ, HasDerivAt P (g t) t)
    (hHolder : ∀ x ∈ Ioo 0 δ, ∀ y ∈ Ioo 0 δ, |g x - g y| ≤ M * |x - y| ^ α)
    (hR : (fun t : ℝ => P t - c * t ^ p) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t ^ ((p - 1) + (p - 1) / α))) :
    Tendsto (fun t : ℝ => g t / t ^ (p - 1)) (𝓝[>] 0) (𝓝 (p * c)) := by
  have hM : 0 ≤ M := by
    have hl : δ / 3 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
    have hr : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
    have hb := hHolder (δ / 3) hl (δ / 2) hr
    have hdist : 0 < |δ / 3 - δ / 2| ^ α :=
      Real.rpow_pos_of_pos (abs_pos.mpr (by linarith)) _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) hdist
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let r := p - 1
  let β := r / α
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hβ : 1 ≤ β := (le_div_iff₀ hα).2 (by dsimp [r]; linarith)
  have hβα : β * α = r := div_mul_cancel₀ _ hα.ne'
  have hfn : ContinuousAt (fun x : ℝ => p * c * (x ^ r - 1)) 1 :=
    continuousAt_const.mul
      ((Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).sub continuousAt_const)
  obtain ⟨ρ, hρ, hmain⟩ := Metric.continuousAt_iff.mp hfn (ε / 4) (by positivity)
  let k := ε / (4 * (M + 1))
  have hk0 : 0 < k := div_pos hε (by positivity)
  have hkε : k * (4 * (M + 1)) ≤ ε := by
    dsimp [k]
    exact le_of_eq (div_mul_cancel₀ ε (by positivity))
  let ξ := k ^ α⁻¹
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos hk0 _
  have hξpow : ξ ^ α = k := by
    dsimp [ξ]
    rw [← Real.rpow_mul hk0.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  let η := min (min 1 (ρ / 2)) ξ
  have hη0 : 0 < η := lt_min (lt_min one_pos (by positivity)) hξ0
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηρ : η < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hηpow : η ^ α ≤ k :=
    (Real.rpow_le_rpow hη0.le (min_le_right _ _) hα.le).trans_eq hξpow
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
  let q := r + β
  have hq : 0 ≤ q := add_nonneg hrpos.le (by linarith)
  let κ := ε * η / (4 * (2 ^ q + 1))
  have hκ : 0 < κ := div_pos (mul_pos hε hη0) (by positivity)
  have hκeq : κ * (2 ^ q + 1) = ε * η / 4 := by
    dsimp [κ]
    field_simp
  let R := fun t : ℝ => P t - c * t ^ p
  have hRD (t : ℝ) (ht : t ∈ Ioo 0 δ) :
      HasDerivAt R (g t - p * c * t ^ r) t := by
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).const_mul c
    have hpoly : HasDerivAt (fun x : ℝ => c * x ^ p) (p * c * t ^ r) t := by
      convert hd using 1
      dsimp [r]
      ring
    exact (hD t ht).sub hpoly
  have hrsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖R t‖ ≤ κ * ‖t ^ q‖ := hR.def hκ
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
  obtain ⟨z, hz, hsec⟩ := exists_hasDerivAt_eq_slope R (fun x => g x - p * c * x ^ r) hspan
    (fun x hx => (hRD x (hsegment hx)).continuousAt.continuousWithinAt)
    (fun x hx => hRD x (hsegment (Ioo_subset_Icc_self hx)))
  have hsplit : b t - t = h t := by dsimp [b]; ring
  rw [hsplit] at hsec
  have hzt : 0 ≤ z - t := sub_nonneg.mpr hz.1.le
  have hzh : z - t ≤ h t := by linarith [hz.2.le, hsplit]
  have htd : t ∈ Ioo 0 δ := hsegment ⟨le_rfl, hspan.le⟩
  have hzd : z ∈ Ioo 0 δ := hsegment ⟨hz.1.le, hz.2.le⟩
  have hmod : |g t - g z| ≤ M * k * t ^ r := by
    have h1 := hHolder t htd z hzd
    rw [abs_sub_comm t z, abs_of_nonneg hzt] at h1
    calc
      _ ≤ M * (h t) ^ α :=
        h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hzt hzh hα.le) hM)
      _ = M * η ^ α * t ^ r := by
        dsimp [h]
        rw [Real.mul_rpow hη0.le (Real.rpow_nonneg ht0.le _),
          ← Real.rpow_mul ht0.le, hβα, mul_assoc]
      _ ≤ _ := by gcongr
  have hrpowpos : 0 < t ^ r := Real.rpow_pos_of_pos ht0 _
  have hpoly : |p * c * (z ^ r - t ^ r)| ≤ ε / 4 * t ^ r := by
    have hkt : z - t ≤ η * t := hzh.trans hh
    have heq : z / t - 1 = (z - t) / t := by field_simp
    have hclose : dist (z / t) 1 < ρ := by
      rw [Real.dist_eq, heq, abs_of_nonneg (div_nonneg hzt ht0.le)]
      exact ((div_le_iff₀ ht0).2 hkt).trans_lt hηρ
    have hratio : z ^ r = (z / t) ^ r * t ^ r := by
      rw [← Real.mul_rpow (div_nonneg (ht0.le.trans hz.1.le) ht0.le) ht0.le,
        div_mul_cancel₀ _ ht0.ne']
    rw [hratio, show p * c * ((z / t) ^ r * t ^ r - t ^ r) =
      (p * c * ((z / t) ^ r - 1)) * t ^ r by ring, abs_mul, abs_of_pos hrpowpos]
    refine mul_le_mul_of_nonneg_right ?_ hrpowpos.le
    simpa only [Real.dist_eq, Real.one_rpow, sub_self, mul_zero, sub_zero]
      using (hmain hclose).le
  have habs : |R (b t) - R t| ≤ κ * (2 ^ q + 1) * t ^ q := by
    have hpow : b t ^ q ≤ (2 * t) ^ q := Real.rpow_le_rpow hb0.le hbt hq
    have hL : |R (b t)| ≤ κ * (2 ^ q * t ^ q) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb0.le _)] at hRb
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
      exact hRb.trans (mul_le_mul_of_nonneg_left hpow hκ.le)
    have hU : |R t| ≤ κ * t ^ q := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)] using hRt
    calc
      |R (b t) - R t| ≤ |R (b t)| + |R t| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (R (b t)) 0 (R t)
      _ ≤ κ * (2 ^ q * t ^ q) + κ * t ^ q := add_le_add hL hU
      _ = _ := by ring
  have hrem : |g z - p * c * z ^ r| ≤ ε / 4 * t ^ r := by
    rw [hsec, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    refine habs.trans_eq ?_
    rw [hκeq]
    dsimp [q, h]
    rw [Real.rpow_add ht0]
    ring
  rw [Real.dist_eq, show g t / t ^ r - p * c = (g t - p * c * t ^ r) / t ^ r by field_simp,
    abs_div, abs_of_pos hrpowpos, div_lt_iff₀ hrpowpos]
  have hs : g t - p * c * t ^ r =
      (g t - g z) + ((g z - p * c * z ^ r) + p * c * (z ^ r - t ^ r)) := by ring
  rw [hs]
  refine (abs_add_le _ _).trans_lt ?_
  have hsum := add_le_add hmod ((abs_add_le _ _).trans (add_le_add hrem hpoly))
  refine hsum.trans_lt ?_
  have hbudget : M * k ≤ ε / 4 := by nlinarith [hk0.le]
  nlinarith [mul_le_mul_of_nonneg_right hbudget hrpowpos.le]



open MeasureTheory

/-- Independent primitive powers on the two incoming sides determine the curvature of the
quadratic envelope at and near the matched cutoffs. -/
theorem quadratic_cutoff_power_curvature_of_holder_primitive_remainders {f : ℝ → ℝ}
    (hclip : ContinuousOn (fun x => max (f x) 0) (Icc (-1 : ℝ) 1)) {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r δ αL αR ML MR pL pR cL cR : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hδ : 0 < δ)
    (hαL : 0 < αL) (hαR : 0 < αR) (hpL : 1 + αL ≤ pL) (hpR : 1 + αR ≤ pR)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (hL : ∀ x ∈ Icc 0 (min δ (1 - r)), ∀ y ∈ Icc 0 (min δ (1 - r)),
      |f (-1 + x) - f (-1 + y)| ≤ ML * |x - y| ^ αL)
    (hR : ∀ x ∈ Icc 0 (min δ (1 - r)), ∀ y ∈ Icc 0 (min δ (1 - r)),
      |f (r + x) - f (r + y)| ≤ MR * |x - y| ^ αR)
    (hPL : (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) - cL * t ^ pL) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ ((pL - 1) + (pL - 1) / αL)))
    (hPR : (fun t : ℝ => (∫ x in r..(r + t), f x) - cR * t ^ pR) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ ((pR - 1) + (pR - 1) / αR))) :
    let b := 1 - r
    let B := (C : Measure ℝ).real (Ioc r 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    let p := max pL pR
    let σ := (if pL = p then cL ^ (-pL⁻¹) else 0) + (if pR = p then cR ^ (-pR⁻¹) else 0)
    ContDiffAt ℝ 2 H b ∧ HasDerivAt (deriv H) (B / 2) b ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (b - s) ∧ DifferentiableAt ℝ (deriv H) (b - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (b - s) - B / 2) / s ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * p * σ ^ (-p))) := by
  dsimp only
  let d := min δ (1 - r)
  have hd : 0 < d := lt_min hδ (sub_pos.mpr hr.2)
  have holderContinuous {v : ℝ → ℝ} {α M : ℝ} (hα : 0 < α)
      (hv : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, |v x - v y| ≤ M * |x - y| ^ α) :
      ContinuousOn v (Icc 0 d) := by
    let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
    have hcoe : (K : ℝ≥0∞) = ENNReal.ofReal (max M 0) := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
      exact Subtype.ext (max_eq_left (le_max_right M 0)).symm
    have hmod : HolderOnWith K ⟨α, hα.le⟩ v (Icc 0 d) := by
      intro x hx y hy
      rw [edist_dist, edist_dist]
      change ENNReal.ofReal (dist (v x) (v y)) ≤
        (K : ℝ≥0∞) * (ENNReal.ofReal (dist x y)) ^ α
      rw [hcoe, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
        ← ENNReal.ofReal_mul (le_max_right M 0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (hv x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.rpow_nonneg (abs_nonneg _) _))
    exact hmod.continuousOn hα
  have hFTC {a : ℝ} (hv : ContinuousOn (fun x => f (a + x)) (Icc 0 d))
      (t : ℝ) (ht : t ∈ Ioo 0 d) :
      HasDerivAt (fun u => ∫ x in a..(a + u), f x) (f (a + t)) t := by
    let v := fun x : ℝ => f (a + x)
    have hi : IntervalIntegrable v volume 0 t :=
      (hv.mono fun x hx => ⟨hx.1, hx.2.trans ht.2.le⟩).intervalIntegrable_of_Icc ht.1.le
    have hvAt (x : ℝ) (hx : x ∈ Ioo 0 d) : ContinuousAt v x :=
      (hv x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hm : StronglyMeasurableAtFilter v (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hvAt t ht
    convert intervalIntegral.integral_hasDerivAt_right hi hm (hvAt t ht) using 1
    funext u
    simpa only [zero_add, add_zero, add_comm, v] using
      (intervalIntegral.integral_comp_add_right f a (a := 0) (b := u)).symm
  have hdenL := density_rate_of_holder_power_primitive hpL hαL hd
    (hFTC (holderContinuous hαL hL))
    (fun x hx y hy => hL x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)) hPL
  have hdenR := density_rate_of_holder_power_primitive hpR hαR hd
    (hFTC (holderContinuous hαR hR))
    (fun x hx y hy => hR x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)) hPR
  let g := fun x : ℝ => max (f x) 0
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := hclip
  have hgn (x : ℝ) : 0 ≤ g x := le_max_right _ _
  have hcap : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (g x)) := by
    rw [hC]
    congr 1
    funext x
    change ENNReal.ofReal (f x) = ENNReal.ofReal (max (f x) 0)
    rcases le_total (f x) 0 with hx | hx
    · rw [max_eq_right hx, ENNReal.ofReal_eq_zero.mpr hx, ENNReal.ofReal_zero]
    · rw [max_eq_left hx]
  have hpL0 : 0 < pL := by linarith
  have hpR0 : 0 < pR := by linarith
  have positivePartRate {u : ℝ → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
      (hu : Tendsto (fun t : ℝ => u t / t ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (p * c))) :
      Tendsto (fun t : ℝ => max (u t) 0 / t ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (p * c)) := by
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin, hu.eventually (Ioi_mem_nhds (mul_pos hp hc))]
      with t (ht : 0 < t) (hpos : 0 < u t / t ^ (p - 1))
    rw [max_eq_left ((div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht _)).mp hpos).le]
  have hleft : Tendsto (fun t : ℝ => g (-1 + t) / t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (pL * cL)) := positivePartRate hpL0 hcL hdenL
  have hright : Tendsto (fun t : ℝ => g (r + t) / t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (pR * cR)) := positivePartRate hpR0 hcR hdenR
  have hSecond := quadratic_cutoff_boundary_curvature_power hg (fun x _ => hgn x) hcap hr rfl
    (mul_pos hpL0 hcL) (mul_pos hpR0 hcR) hleft hright
  dsimp only at hSecond
  have hCoeffL : pL * cL / pL = cL := by field_simp
  have hCoeffR : pR * cR / pR = cR := by field_simp
  rw [hCoeffL, hCoeffR] at hSecond
  have hpR1 : 0 < pR - 1 := by linarith
  have hpowZero : Tendsto (fun t : ℝ => t ^ (pR - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hpR1.ne'] using
      (Real.continuousAt_rpow_const 0 (pR - 1) (Or.inr hpR1.le)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hDensityZero : Tendsto (fun t : ℝ => g (r + t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := hright.mul hpowZero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  have hgAt : ContinuousAt g r :=
    (hg r (Ioo_subset_Icc_self hr)).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hshift : Tendsto (fun t : ℝ => r + t) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    simpa only [add_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
        |>.const_add r
  have hgzero : g r = 0 := tendsto_nhds_unique (hgAt.tendsto.comp hshift) hDensityZero
  have hAnchor := quadratic_cutoff_boundary_smoothness hg (fun x _ => hgn x) hcap hr rfl
  dsimp only at hAnchor
  simp only [hgzero, mul_zero] at hAnchor
  refine ⟨hAnchor.1.mpr True.intro, hAnchor.2 True.intro, ?_, hSecond.2⟩
  have harg : Tendsto (fun s : ℝ => 1 - r - s) (𝓝[>] (0 : ℝ)) (𝓝 (1 - r)) := by
    simpa only [sub_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
        |>.const_sub (1 - r)
  have hSmooth := (hAnchor.1.mpr True.intro).eventually (by norm_num)
  filter_upwards [harg.eventually hSmooth, hSecond.1] with s hs h2
  exact ⟨hs.differentiableAt (by norm_num), h2⟩

end CostTransport.CutoffEnvelope
