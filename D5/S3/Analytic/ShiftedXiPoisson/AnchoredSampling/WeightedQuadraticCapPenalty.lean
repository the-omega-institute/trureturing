/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: Fourth-order value difference on a quadratic weighted cap offset. -/

import D5.S3.Analytic.Asymptotics.StationarySliceTaylor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

/-! The cap moves the stationary outer root by order two, so the value changes by order four. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty

open _root_.Asymptotics Filter Set
open scoped _root_.Asymptotics
open scoped ContDiff Topology
open AnchoredSamplingWeightedOuter
  (weightedCost weighted_outer_endpoint_criterion)
open AnchoredSamplingUniqueness (legalRatios)
open WeightedTransitionAnalytic
  (signedCost signedCost_analytic innerEquation inner_minimizer_stationary)
open WeightedTransitionQuadratic
  (weightedCost_root_slice scaleOneInnerCost weighted_optimal_right_parameters)
open WeightedTransitionInnerCurvature (correctionU)
open WeightedMovingScalePenalty
  (optimal_root_with_cap analytic_inner_slice reduced_cost_of_capped_minimum
    correction_value_at_origin unit_outer_root_approximation reduced_cost_joint_remainder)

private theorem quarticOfClippingRemainder {g d : ℝ → ℝ} {K c : ℝ}
    (hd : Tendsto (fun δ => d δ / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hrem : (fun δ => g δ - K / 2 * d δ ^ 2) =o[𝓝[>] (0 : ℝ)] (fun δ => d δ ^ 2)) :
    Tendsto (fun δ => g δ / δ ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * c ^ 2)) := by
  let err : ℝ → ℝ := fun δ => g δ - K / 2 * d δ ^ 2
  have h0 : Tendsto (fun δ => err δ / d δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hrem.tendsto_div_nhds_zero
  have hsq : Tendsto (fun δ => (d δ / δ ^ 2) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ 2)) :=
    hd.pow 2
  have hlim := ((tendsto_const_nhds (x := K / 2)).mul hsq).add (h0.mul hsq)
  rw [zero_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hrem.eventually_mul_div_cancel] with δ he
  change err δ / d δ ^ 2 * d δ ^ 2 = err δ at he
  rw [div_pow, ← pow_mul]
  rw [show (2 : ℕ) * 2 = 4 by decide]
  rw [← mul_div_assoc, ← mul_div_assoc, he, ← add_div]
  rw [show K / 2 * d δ ^ 2 + err δ = g δ by simp [err]]

private theorem clippedDistanceLimit {q : ℝ → ℝ} {C E offset : ℝ}
    (hq : Tendsto (fun δ => (q δ - C * δ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 E)) :
    Tendsto (fun δ => max (C * δ + offset * δ ^ 2 - q δ) 0 / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (max (offset - E) 0)) := by
  have hlim : Tendsto (fun δ => max (offset - (q δ - C * δ) / δ ^ 2) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (max (offset - E) 0)) :=
    (tendsto_const_nhds.sub hq).max tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  have hδpos : 0 < δ := hδ
  rw [← max_div_div_right (sq_nonneg δ), zero_div]
  congr 1
  field_simp [hδpos.ne']
  ring

private theorem reduced_optimum_stationary {α β δ a : ℝ}
    {X : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hδα : δ ≤ α)
    (hz : z ∈ legalRatios)
    (hmin : IsMinOn (fun p : ℝ × ℝ => weightedCost α β (α - δ) 1 p.1 p.2) legalRatios z)
    (ha : a = √(1 - z.2)) (haPos : 0 < a)
    (hps : ∀ᶠ p in 𝓝 (δ, a), 0 < X p ∧ X p < 1 - p.2 ^ 2 ∧
      innerEquation α β (p.1, (X p, p.2)) = 0)
    (hdiff : DifferentiableAt ℝ (fun u => signedCost α β (δ, (X (δ, u), u))) a) :
    HasDerivAt (fun u => signedCost α β (δ, (X (δ, u), u))) 0 a := by
  let f : ℝ → ℝ := fun u => signedCost α β (δ, (X (δ, u), u))
  have hs := hps.self_of_nhds
  have he := reduced_cost_of_capped_minimum hα hβ hδα
    (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hz hmin
    (by simpa using ha) ⟨hs.1, hs.2.1⟩ hs.2.2
  simp only [one_pow, div_one] at he
  have hp : Tendsto (fun u : ℝ => (δ, u)) (𝓝 a) (𝓝 (δ, a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hm : IsLocalMin f a := by
    filter_upwards [hp.eventually hps, Ioi_mem_nhds haPos] with u hu huPos
    have hmem : (X (δ, u), 1 - u ^ 2) ∈ legalRatios :=
      ⟨hu.1, hu.2.1, sub_le_self 1 (sq_nonneg u)⟩
    have h₀ : 0 ≤ u := (show 0 < u from huPos).le
    have hx : 0 < X (δ, u) := hu.1
    have hg : X (δ, u) < 1 - u ^ 2 := hu.2.1
    change f a ≤ f u
    rw [show f a = _ from he.symm]
    rw [show f u = weightedCost α β (α - δ) 1 (X (δ, u)) (1 - u ^ 2) from
      (weightedCost_root_slice hα hβ.le hδα hx h₀ hg).symm]
    exact @hmin (X (δ, u), 1 - u ^ 2) hmem
  have hd := hdiff.hasDerivAt
  change HasDerivAt f (deriv f a) a at hd
  rw [hm.deriv_eq_zero] at hd
  exact hd


/-- The normalized cost penalty on a quadratic cap offset has a fourth-order limit. -/
theorem weighted_quartic_moving_cap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (offset : ℝ)
    (opt : ℝ × ℝ → ℝ × ℝ)
    (hopt : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - p.2) p.1 z.1 z.2) legalRatios (opt p)) :
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    let K := (4 - x) * D / s ^ 2
    let r := fun δ => C * δ + offset * δ ^ 2
    let t := fun δ => 1 - (r δ) ^ 2
    let m := fun p : ℝ × ℝ => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
    Tendsto (fun δ => (m (t δ, δ) / (t δ) ^ 3 - m (1, δ)) / δ ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * (max (offset - E) 0) ^ 2)) := by
  dsimp only
  let l := 𝓝[>] (0 : ℝ)
  let x := (opt (1, 0)).1
  let s := 1 - x
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  let C := s / D
  let E := 2 * s * (2 * s + 1) / D ^ 2
  let K := (4 - x) * D / s ^ 2
  let r := fun δ : ℝ => C * δ + offset * δ ^ 2
  let t := fun δ : ℝ => 1 - (r δ) ^ 2
  let m := fun p : ℝ × ℝ => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
  let a := fun δ : ℝ => √(1 - (opt (1, δ)).2)
  let b := fun δ : ℝ => max (r δ) (a δ)
  change Tendsto (fun δ => (m (t δ, δ) / (t δ) ^ 3 - m (1, δ)) / δ ^ 4)
    l (𝓝 (K / 2 * (max (offset - E) 0) ^ 2))
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hunit (δ : ℝ) (hδ : δ ≤ α) :
      opt (1, δ) ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt (1, δ)) :=
    hopt (1, δ) ⟨h1, hδ⟩
  have hunitR : ∀ δ ∈ Icc (0 : ℝ) α, opt (1, δ) ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt (1, δ)) :=
    fun δ hδ => hunit δ hδ.2
  obtain ⟨hC, ha₀, haApprox⟩ := unit_outer_root_approximation hα hβ hunit
  change 0 < C at hC
  change a 0 = 0 at ha₀
  have hzero := hunit 0 hα.le
  have hx : x ∈ Ioo 0 1 := ⟨hzero.1.1, hzero.1.2.1.trans_le hzero.1.2.2⟩
  have hbaseline := inner_minimizer_stationary hα hβ hα.le hzero.1 hzero.2
  change innerEquation α β (0, (x, a 0)) = 0 at hbaseline
  rw [ha₀] at hbaseline
  obtain ⟨X, hX₀, hX, hstat⟩ := analytic_inner_slice hα hβ hx hbaseline
  let F : ℝ × ℝ → ℝ := fun p => signedCost α β (p.1, (X p, p.2))
  have hF : ContDiffAt ℝ 2 F (0, 0) := by
    have hs := signedCost_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
      (by simpa using hx.2)
    have hP : ContDiffAt ℝ ω (fun p : ℝ × ℝ => (p.1, (X p, p.2))) (0, 0) := by
      exact contDiffAt_fst.prodMk (hX.prodMk contDiffAt_snd)
    have hs' : ContDiffAt ℝ ω (signedCost α β) ((fun p : ℝ × ℝ => (p.1, (X p, p.2))) (0, 0)) := by
      simpa [hX₀] using hs
    have hh := hs'.comp ((0, 0) : ℝ × ℝ) hP
    exact hh.of_le (by simp)
  obtain ⟨hU, hV⟩ := correction_value_at_origin (α := α) (β := β) hx.2
  have hU' : correctionU α β (0, (x, 0)) = K / 2 := by
    change _ = (4 - x) * D / s ^ 2 / 2
    rw [hU]
    dsimp only [D, s]
    rw [div_div, mul_comm ((1 - x) ^ 2) 2]
  have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : (fun q => F (0, q) - F (0, 0) - K / 2 * q ^ 2) =o[l] (fun q => q ^ 2) := by
    have hqpos : ∀ᶠ q in l, 0 ≤ q := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hq
      exact (show 0 < q from hq).le
    have hh := reduced_cost_joint_remainder (l := l) (d := fun _ => 0) (a := fun q => q)
      (b := fun _ => 0) (radius := fun q => q) hα hβ hx hU' hV hX₀ hX.continuousAt hstat
      tendsto_const_nhds hδ tendsto_const_nhds (Eventually.of_forall fun _ => hα.le)
      hqpos
      (Eventually.of_forall fun _ => le_rfl) (isBigO_zero _ _) (isBigO_refl _ l) (isBigO_zero _ _)
    simpa [F] using hh
  have haT : Tendsto a l (𝓝 0) := by
    have hpos : Tendsto (fun δ : ℝ => max (C * δ) 0) l (𝓝 0) := by
      simpa using (hδ.const_mul C).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hsmall : (fun δ => a δ - max (C * δ) 0) =o[l] (fun δ => δ) :=
      haApprox.mono nhdsWithin_le_nhds
    simpa only [add_zero, zero_add, sub_add_cancel] using
      (hsmall.tendsto_zero_of_tendsto hδ).add hpos
  have hrT : Tendsto r l (𝓝 0) := by
    simpa [r] using (hδ.const_mul C).add ((hδ.pow 2).const_mul offset)
  have hbT : Tendsto b l (𝓝 0) := by simpa [b] using hrT.max haT
  have hab : ∀ᶠ δ in l, a δ ≤ b δ := Eventually.of_forall fun _ => le_max_right _ _
  have hright : ∀ᶠ δ in l, 0 < δ ∧ δ ≤ α :=
    weighted_optimal_right_parameters hα
  have hstatLoc := hstat.eventually_nhds
  have hFLoc := hF.eventually (by simp)
  have haStat : ∀ᶠ δ in l, HasDerivAt (fun u => F (δ, u)) 0 (a δ) := by
    filter_upwards [hright, (hδ.prodMk_nhds haT).eventually hstatLoc,
      (hδ.prodMk_nhds haT).eventually hFLoc] with δ hδr hst hdf
    have ho := hunit δ hδr.2
    have hv : (opt (1, δ)).2 < 1 :=
      (weighted_outer_endpoint_criterion hα.le hβ (sub_nonneg.mpr hδr.2)).2.2
        (by linarith [hδr.1]) (opt (1, δ)) ho
    have hdiff : DifferentiableAt ℝ (fun u => F (δ, u)) (a δ) :=
      (hdf.comp (a δ) (by fun_prop)).differentiableAt (by norm_num)
    exact reduced_optimum_stationary hα.le hβ hδr.2 ho.1 ho.2 rfl
      (Real.sqrt_pos.mpr (sub_pos.mpr hv)) hst hdiff
  have hrem : (fun δ => F (δ, b δ) - F (δ, a δ) -
      K / 2 * (b δ - a δ) ^ 2) =o[l] (fun δ => (b δ - a δ) ^ 2) :=
    D5.S3.Analytic.Asymptotics.StationarySliceTaylor.stationary_slice_remainder
      (F := F) (a := a) (b := b) (U := K / 2) hF hbase haT hbT hab haStat
  have hqE := (WeightedOuterRootSecondOrder.weighted_outer_root_second_order hα hβ
    (fun δ => opt (1, δ)) hunitR).2
  change Tendsto (fun δ => (a δ - C * δ) / δ ^ 2) l (𝓝 E) at hqE
  have hd : Tendsto (fun δ => (b δ - a δ) / δ ^ 2) l (𝓝 (max (offset - E) 0)) := by
    simpa only [r, b, ← max_sub_sub_right, sub_self] using clippedDistanceLimit (offset := offset) hqE
  have hrpos : ∀ᶠ δ in l, 0 ≤ r δ := by
    have hC' : Tendsto (fun δ : ℝ => C + offset * δ) l (𝓝 C) := by
      simpa using (tendsto_const_nhds (x := C)).add (hδ.const_mul offset)
    filter_upwards [hC'.eventually (Ioi_mem_nhds hC), hright] with δ hC' hp
    have hp' : 0 < C + offset * δ := hC'
    change 0 ≤ C * δ + offset * δ ^ 2
    nlinarith only [mul_nonneg hp'.le hp.1.le]
  have ht : ∀ᶠ δ in l, t δ ∈ Ioc 0 1 := by
    filter_upwards [((hrT.pow 2).eventually (Iio_mem_nhds (show (0 : ℝ)^2 < 1 by norm_num)))]
      with δ h
    exact ⟨sub_pos.mpr h, sub_le_self _ (sq_nonneg _)⟩
  have hmatch : (fun δ => F (δ, b δ) - F (δ, a δ)) =ᶠ[l]
      fun δ => m (t δ, δ) / (t δ) ^ 3 - m (1, δ) := by
    filter_upwards [hright, hrpos, ht, (hδ.prodMk_nhds haT).eventually hstat,
      (hδ.prodMk_nhds hbT).eventually hstat] with δ hδr hpos ht hsa hsb
    have ho := hopt (t δ, δ) ⟨ht, hδr.2⟩
    have hunitδ := hunit δ hδr.2
    have hrEq : √(1 - t δ) = r δ := by
      dsimp only [t]
      rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonneg hpos]
    have hbEq : b δ = √(1 - t δ * (opt (t δ, δ)).2) := by
      rw [show b δ = max (r δ) (a δ) from rfl, ← hrEq]
      exact (optimal_root_with_cap hα.le hβ (sub_nonneg.mpr hδr.2) ht hunitδ ho).symm
    have hcb := reduced_cost_of_capped_minimum hα.le hβ hδr.2 ht ho.1 ho.2 hbEq
      ⟨hsb.1, hsb.2.1⟩ hsb.2.2
    have haEq : a δ = √(1 - 1 * (opt (1, δ)).2) := by simp [a]
    have hca := reduced_cost_of_capped_minimum hα.le hβ hδr.2 h1 hunitδ.1 hunitδ.2 haEq
      ⟨hsa.1, hsa.2.1⟩ hsa.2.2
    simp only [one_pow, div_one] at hca
    exact congrArg₂ (· - ·) hcb.symm hca.symm
  refine (quarticOfClippingRemainder (g := fun δ => F (δ, b δ) - F (δ, a δ))
    (d := fun δ => b δ - a δ) (K := K) hd hrem).congr' ?_
  filter_upwards [hmatch] with δ h
  exact congrArg (fun y : ℝ => y / δ ^ 4) h

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty
