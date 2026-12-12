/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExtremeRatioCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExtremeRatioCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Attained share curvature in the two extreme tolerance-to-critical ratio regimes. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature

/-! The Hessian at the minimizing ratio gives the curvature normalization when the
tolerance ratio and the critical parameter vanish at different rates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature

open AnchoredSamplingUniqueness (legalRatios)
open WeightedToleranceCrossover
  (allocationCost criticalParameter critical_parameter discountDeriv outer scaleFromCritical)
open WeightedToleranceJointSaturationCurvature
  (attained_ratio_tendsto critical_parameter_tendsto curvature_in_ratio endpoint_stationary
    endpointSecond normalized_endpoint_hessian outer_tendsto scale_ratio)

noncomputable section

/-- At the two extreme tolerance-to-critical ratios, the attained share curvature has
different normalizations and positive limiting constants. -/
theorem weighted_anchor_share_extreme_ratio_saturation_curvature {γ : ℝ} (hγ : 0 < γ) :
    let readCost := fun input : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) =>
      allocationCost γ input.2.1 input.1 input.2.2.1 input.2.2.2
    let cost := fun t η r z => readCost (t, η, r, z)
    ∀ (t η p : ℕ → ℝ),
      (∀ n, t n ∈ Ioc 0 1) → (∀ n, η n ∈ Ioc 0 1) → (∀ n, p n ∈ Ioo 0 1) →
      let v := fun n => criticalParameter (t n)
      ∀ (opt : ℕ → ℝ → ℝ × ℝ),
        (∀ n, ∀ r ∈ Ioo 0 1,
          opt n r ∈ legalRatios ∧ IsMinOn (cost (t n) (η n) r) legalRatios (opt n r)) →
        let m := fun n r => cost (t n) (η n) r (opt n r)
        (Tendsto t atTop (𝓝 0) → Tendsto (fun n => η n / v n) atTop (𝓝 0) →
          Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * η n ^ 3 * v n ^ 4))
            atTop (𝓝 (4 / 3))) ∧
        (Tendsto η atTop (𝓝 0) → Tendsto (fun n => v n / η n) atTop (𝓝 0) →
          Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * η n ^ 7))
            atTop (𝓝 ((8 / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)))) := by
  intro readCost cost t η p ht hη hp v opt hopt m
  have hvpos n : 0 < v n := (critical_parameter (ht n)).1
  by_cases hscales : Tendsto t atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0)
  swap
  · constructor
    · intro htlim hηv
      exfalso
      apply hscales
      refine ⟨htlim, ?_⟩
      have hv := critical_parameter_tendsto htlim
      have h : Tendsto (fun n => η n / v n * v n) atTop (𝓝 0) := by simpa using hηv.mul hv
      exact h.congr fun n => div_mul_cancel₀ _ (hvpos n).ne'
    · intro hηlim hvη
      exfalso
      apply hscales
      refine ⟨?_, hηlim⟩
      have hvprod : Tendsto (fun n => v n / η n * η n) atTop (𝓝 0) := by
        simpa using hvη.mul hηlim
      have hv : Tendsto v atTop (𝓝 0) :=
        hvprod.congr fun n => div_mul_cancel₀ _ (hη n).1.ne'
      have htprod : Tendsto (fun n => scaleFromCritical (v n)) atTop (𝓝 0) := by
        have hsq := hv.pow 2
        have hdiff : Tendsto (fun n => 1 - v n ^ 2) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
        simpa [scaleFromCritical, mul_assoc] using ((hsq.const_mul 4).mul hdiff)
      exact htprod.congr fun n => (critical_parameter (ht n)).2.2.1.symm
  obtain ⟨htlim, hηlim⟩ := hscales
  have hv := critical_parameter_tendsto htlim
  let x := fun n => (opt n (p n)).1
  let q := fun n => γ * η n ^ 3
  let H := fun n => endpointSecond γ (q n) (t n) (p n) (x n)
  let B := fun n => x n * H n / γ
  let D := fun n => discountDeriv (t n) (x n)
  have hp' n := Ioo_subset_Icc_self (hp n)
  have hx n : x n ∈ Ioo 0 1 := by
    have hz := (hopt n (p n) (hp n)).1
    exact ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  have htv : Tendsto (fun n => t n / v n ^ 2) atTop (𝓝 4) :=
    scale_ratio ht hv
  have hcbrt : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hcbrt_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have he : Tendsto (fun n => x n / η n) atTop (𝓝 ((2 : ℝ) ^ ((1 : ℝ) / 3))) :=
    attained_ratio_tendsto hγ ht hη hp' htlim hηlim (fun n => hopt n (p n) (hp n))
  have hxlim : Tendsto x atTop (𝓝 0) := by
    have h : Tendsto (fun n => x n / η n * η n) atTop (𝓝 0) := by
      simpa using he.mul hηlim
    exact h.congr fun n => div_mul_cancel₀ _ (hη n).1.ne'
  have hηx : Tendsto (fun n => η n / x n) atTop (𝓝 (((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹)) :=
    (he.inv₀ hcbrt.ne').congr fun n => inv_div (x n) (η n)
  have hηx_cube : Tendsto (fun n => (η n / x n) ^ 3) atTop (𝓝 (1 / 2)) := by
    simpa only [inv_pow, hcbrt_cube, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using hηx.pow 3
  have hqx : Tendsto (fun n => q n / (γ * x n ^ 3)) atTop (𝓝 (1 / 2)) := by
    refine hηx_cube.congr fun n => ?_
    dsimp [q]
    rw [div_pow, mul_div_mul_left _ _ hγ.ne']
  have hxx : Tendsto (fun n => x n / x n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_self (hx n).1.ne').symm
  have hB : Tendsto B atTop (𝓝 24) :=
    normalized_endpoint_hessian hγ (fun n => (hx n).1) hx ht hp' hxlim htlim hxx hqx
  have hgap : Tendsto (fun n => 1 - x n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hxlim
  have hA : Tendsto (fun n => 8 - 2 * t n) atTop (𝓝 8) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).sub (htlim.const_mul 2)
  have hregular : Tendsto (fun n => outer (t n) / (1 - x n) ^ 2) atTop (𝓝 1) := by
    have h := (outer_tendsto htlim).div (hgap.pow 2) (by norm_num)
    change Tendsto (fun n => outer (t n) / (1 - x n) ^ 2) atTop (𝓝 (1 / 1 ^ 2)) at h
    simpa only [one_pow, div_one] using h
  have hcurv n : 0 < H n ∧ -deriv (deriv (m n)) (p n) = q n ^ 2 * D n ^ 2 / H n := by
    obtain ⟨hz, hm⟩ := hopt n (p n) (hp n)
    exact curvature_in_ratio hγ (hη n) (ht n) (hp n) (hopt n)
      (endpoint_stationary hγ (hη n) (ht n) (hp' n) hz hm)
  constructor
  · intro _ hηv
    have hxv : Tendsto (fun n => x n / v n) atTop (𝓝 0) := by
      have h : Tendsto (fun n => x n / η n * (η n / v n)) atTop (𝓝 0) := by
        simpa using he.mul hηv
      refine h.congr fun n => ?_
      field_simp [(hη n).1.ne', (hvpos n).ne']
    let S := fun n => (x n / v n) ^ 2 * D n
    have hS : Tendsto S atTop (𝓝 (-8)) := by
      have h := hA.mul (((hxv.pow 2).mul hregular).sub (htv.div_const 4))
      rw [show (8 * (0 ^ 2 * 1 - 4 / 4) : ℝ) = -8 by norm_num] at h
      refine h.congr fun n => ?_
      dsimp [S, D, discountDeriv]
      field_simp [(hx n).1.ne', (hvpos n).ne', (sub_pos.mpr (hx n).2).ne']
    have h := (hηx_cube.mul (hS.pow 2)).div hB (by norm_num)
    rw [show ((1 / 2) * (-8) ^ 2 / 24 : ℝ) = 4 / 3 by norm_num] at h
    refine h.congr fun n => ?_
    rw [(hcurv n).2]
    dsimp [S, B, q]
    field_simp [hγ.ne', (hη n).1.ne', (hx n).1.ne', (hvpos n).ne', (hcurv n).1.ne']
  · intro _ hvη
    have hvx : Tendsto (fun n => v n / x n) atTop (𝓝 0) := by
      have h : Tendsto (fun n => v n / η n * (η n / x n)) atTop (𝓝 0) := by
        simpa using hvη.mul hηx
      refine h.congr fun n => ?_
      field_simp [(hη n).1.ne', (hx n).1.ne']
    have hD : Tendsto D atTop (𝓝 8) := by
      have h := hA.mul (hregular.sub ((htv.mul (hvx.pow 2)).div_const 4))
      rw [show (8 * (1 - 4 * 0 ^ 2 / 4) : ℝ) = 8 by norm_num] at h
      refine h.congr fun n => ?_
      dsimp [D, discountDeriv]
      field_simp [(hx n).1.ne', (hvpos n).ne', (sub_pos.mpr (hx n).2).ne']
    have h := (he.mul (hD.pow 2)).div hB (by norm_num)
    rw [show ((2 : ℝ) ^ ((1 : ℝ) / 3) * 8 ^ 2 / 24) =
      (8 / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) by ring] at h
    refine h.congr fun n => ?_
    rw [(hcurv n).2]
    dsimp [B, q]
    field_simp [hγ.ne', (hη n).1.ne', (hx n).1.ne', (hcurv n).1.ne']

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature
