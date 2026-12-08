/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Basic]
   utility: none
   digest: The minimizing ratio of the anchored gap has an exact right slope at zero. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleSlope
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate

import Mathlib.Analysis.Calculus.Deriv.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope

open AnchoredSamplingUniqueness (normalizedCost)
open ZeroScaleSlope (endpointFactor scaleDifference cost_endpoint_factor cost_scale_difference
  endpoint_factor_continuous scale_difference_continuous anchor_slope)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open AnchoredSamplingOptimizerPaths (hasDerivAt_gap_of_off_diagonal gapStationaryEquation)
open AnchoredSamplingZeroGap (cost_zero_sub_two_thirds optimizer_limits_at_zero)
open AnchoredSamplingNearUnitCertificate (F_radial Er Rr R H)

private noncomputable abbrev a0 : ℝ := 2 / 3
private noncomputable abbrev b0 : ℝ := 1 / Real.sqrt 3

private noncomputable def costDen (r : ℝ) : ℝ := r^2 * (1-r)
private noncomputable def denDerivative (r : ℝ) : ℝ := r*(2-3*r)
private noncomputable def V (t r : ℝ) : ℝ :=
  (-t) / (2 * Real.sqrt (1-t*r) * costDen r) -
    (1 + Real.sqrt (1-t*r)) * denDerivative r / (costDen r)^2 + t/(4*r^2)

private noncomputable def radialDifference (t r : ℝ) : ℝ :=
  (-1) / (2 * Real.sqrt (1-t*r) * costDen r) +
    r/(1 + Real.sqrt (1-t*r))*denDerivative r/(costDen r)^2 + 1/(4*r^2)

private theorem den_ne {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : costDen r ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 hr.1.ne') (sub_pos.mpr hr.2).ne'

private theorem cost_radial {t r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (htr : 0 < 1-t*r) :
    HasDerivAt (normalizedCost t) (V t r) r := by
  have hs : 0 < Real.sqrt (1-t*r) := Real.sqrt_pos.mpr htr
  convert F_radial hr htr using 1
  unfold V Er Rr R H costDen denDerivative
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne', hs.ne']
  ring

private theorem V_zero (r : ℝ) : V 0 r = -2*denDerivative r/(costDen r)^2 := by
  norm_num [V, neg_div]

private theorem radial_difference_eq {t r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hr : r ∈ Ioo 0 1) : V t r - V 0 r = t * radialDifference t r := by
  have hp : 0 < 1-t*r := sub_pos.mpr ((mul_le_of_le_one_left hr.1.le ht.2).trans_lt hr.2)
  let s := Real.sqrt (1-t*r)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hs₁ : 1+s ≠ 0 := by linarith
  have hsq : s^2 = 1-t*r := Real.sq_sqrt hp.le
  rw [V_zero]
  unfold V radialDifference
  change -t / (2*s*costDen r) - (1+s)*denDerivative r/(costDen r)^2 + t/(4*r^2) -
    (-2*denDerivative r/(costDen r)^2) =
      t * (-1 / (2*s*costDen r) + r/(1+s)*denDerivative r/(costDen r)^2 + 1/(4*r^2))
  field_simp [hs.ne', hs₁, den_ne hr, hr.1.ne']
  linear_combination (-8 * s * r^2 * denDerivative r) * hsq

private noncomputable def stationaryFactor (r : ℝ) : ℝ :=
  27*(r-a0)^3*(r+b0)/(r^3*(1-r)^2)

private theorem stationary_at_zero {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    V 0 r * (r-a0) - 2*(normalizedCost 0 r-normalizedCost 0 a0) =
      (r-b0)*stationaryFactor r := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : b0^2 = 1/3 := by
    unfold b0
    rw [div_pow, hs2]
    norm_num
  rw [V_zero, cost_zero_sub_two_thirds hr]
  unfold stationaryFactor costDen denDerivative a0
  have hE : (r-b0)*(r+b0) = r^2 - 1/3 := by linear_combination -hb
  rw [show (r-b0) * (27*(r-2/3)^3*(r+b0)/(r^3*(1-r)^2)) =
      27*(r-2/3)^3*((r-b0)*(r+b0))/(r^3*(1-r)^2) by ring, hE]
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']
  ring

private theorem stationaryFactor_continuous {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt stationaryFactor r := by
  have h : r^3*(1-r)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hr.1.ne') (pow_ne_zero 2 (sub_pos.mpr hr.2).ne')
  unfold stationaryFactor
  fun_prop

private theorem radialDifference_continuous {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => radialDifference p.1 p.2) (0,r) := by
  have hD := den_ne hr
  have h₁ : 2 * Real.sqrt (1-(0:ℝ)*r) * costDen r ≠ 0 := by
    norm_num
    exact hD
  have h₂ : 1+Real.sqrt (1-(0:ℝ)*r) ≠ 0 := by norm_num
  have h₃ : 4*r^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.1.ne')
  have h₄ : (costDen r)^2 ≠ 0 := pow_ne_zero 2 hD
  unfold radialDifference costDen denDerivative at *
  fun_prop

private noncomputable def stationaryPerturbation (t a r : ℝ) : ℝ :=
  radialDifference t r * (r-a) - (a-a0)/t * V 0 r -
    2 * (scaleDifference t r - scaleDifference t a -
      (a-a0)/t * ((a-a0)*endpointFactor a))

private theorem stationary_eq_factor {t a r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) :
    V t r * (r-a) - 2*(normalizedCost t r - normalizedCost t a) =
      (r-b0)*stationaryFactor r + t * stationaryPerturbation t a r := by
  have hF := stationary_at_zero hr
  have hV := radial_difference_eq ht hr
  have htA := cost_scale_difference ht ha
  have htR := cost_scale_difference ht hr
  have hA := cost_endpoint_factor ha
  have hCancel : t * ((a-a0)/t) = a-a0 := by
    field_simp [ht.1.ne']
  unfold stationaryPerturbation
  linear_combination hF + (r-a)*hV - 2*htR + 2*htA + 2*hA +
    (V 0 r - 2*(a-a0)*endpointFactor a)*hCancel

private theorem exact_slope :
    -(radialDifference 0 b0 * (b0-a0) - (5/324) * V 0 b0 -
      2 * (scaleDifference 0 b0 - scaleDifference 0 a0)) / stationaryFactor b0 =
      (2*Real.sqrt 3-3)/81 := by
  let s := Real.sqrt 3
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0<s := Real.sqrt_pos.mpr (by norm_num)
  have hs₂ : s<2 := by nlinarith
  have hb : b0=s/3 := by
    change 1/s=s/3
    apply (div_eq_iff hs₀.ne').2
    nlinarith
  have h3 : (3:ℝ)-s ≠ 0 := by linarith
  have h2 : s-2 ≠ 0 := by linarith
  change _ = (2*s-3)/81
  simp only [stationaryFactor, radialDifference, V_zero, scaleDifference,
    costDen, denDerivative, a0, hb, zero_mul, sub_zero, Real.sqrt_one]
  field_simp [hs₀.ne', h3, h2]
  ring_nf
  have hs3 : s^3=3*s := by linear_combination s*hs
  have hs4 : s^4=9 := by linear_combination (s^2+3)*hs
  have hs5 : s^5=9*s := by linear_combination (s^3+3*s)*hs
  rw [hs5, hs4, hs3, hs]
  ring

/-- The first-order motion of the sharp gap quotient's minimizing ratio toward zero scale. -/
theorem quotient_minimizer_right_slope :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      Tendsto (fun t => (b t - 1 / Real.sqrt 3) / t)
        (𝓝[Ioc 0 1] 0) (𝓝 ((2 * Real.sqrt 3 - 3) / 81)) := by
  dsimp only
  intro a b ha hb
  let l := 𝓝[Ioc (0 : ℝ) 1] 0
  obtain ⟨hA,hB,_⟩ := optimizer_limits_at_zero a b ha hb
  have hd := anchor_slope ha
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hmem : ∀ᶠ t in l, t ∈ Ioc (0 : ℝ) 1 := self_mem_nhdsWithin
  have ha₀ : a0 ∈ Ioo (0 : ℝ) 1 := by norm_num [a0]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hslt : (3/2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hba : b0<a0 := (div_lt_iff₀ hs).2 (by
    change 1 < 2/3*Real.sqrt 3
    linarith)
  have hb₀ : b0 ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hs,hba.trans ha₀.2⟩
  have hn : stationaryFactor b0 ≠ 0 := by
    unfold stationaryFactor
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hba.ne)))
        (add_pos hb₀.1 hb₀.1).ne')
      (mul_ne_zero (pow_ne_zero 3 hb₀.1.ne') (pow_ne_zero 2 (sub_pos.mpr hb₀.2).ne'))
  have hfac := (stationaryFactor_continuous hb₀).tendsto.comp hB
  have hR := (radialDifference_continuous hb₀).tendsto.comp (ht.prodMk_nhds hB)
  have hV : Tendsto (fun t => V 0 (b t)) l (𝓝 (V 0 b0)) := by
    have hD : costDen b0 ≠ 0 := den_ne hb₀
    have hD2 := pow_ne_zero 2 hD
    have hcv : ContinuousAt (V 0) b0 := by
      change ContinuousAt (fun x => V 0 x) b0
      simp_rw [V_zero]
      unfold denDerivative costDen at *
      fun_prop
    exact hcv.tendsto.comp hB
  have hS := (scale_difference_continuous hb₀).tendsto.comp (ht.prodMk_nhds hB)
  have hSa := (scale_difference_continuous ha₀).tendsto.comp (ht.prodMk_nhds hA)
  have hKa := (endpoint_factor_continuous ha₀).tendsto.comp hA
  have hc (v : ℝ) : Tendsto (fun _ : ℝ => v) l (𝓝 v) := tendsto_const_nhds
  have hlim := ((hR.mul (hB.sub hA)).sub (hd.mul hV)).sub
    ((hc 2).mul ((hS.sub hSa).sub (hd.mul ((hA.sub (hc a0)).mul hKa))))
  have hlim' := hlim.neg.div hfac hn
  simp only [sub_self, zero_mul, mul_zero, sub_zero] at hlim'
  rw [exact_slope] at hlim'
  apply hlim'.congr'
  have hfac_ne : ∀ᶠ t in l, stationaryFactor (b t) ≠ 0 :=
    hfac (isOpen_ne.mem_nhds hn)
  filter_upwards [hmem,hB.eventually_lt hA hba,hfac_ne] with t htm hlt hfn
  obtain ⟨hr,hm⟩ := hb t htm
  have hp : 0 < 1-t*b t := sub_pos.mpr ((mul_le_of_le_one_left hr.1.le htm.2).trans_lt hr.2)
  have hderiv := cost_radial hr hp
  have hslope := hasDerivAt_gap_of_off_diagonal hlt.ne hderiv.differentiableAt
  have hz0 := (hm.isLocalMin (isOpen_Ioo.mem_nhds hr)).deriv_eq_zero
  rw [hslope.deriv, div_eq_zero_iff] at hz0
  have hz := hz0.resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hlt.ne))
  simp only [gapStationaryEquation, hderiv.deriv] at hz
  rw [stationary_eq_factor htm (ha t htm).1 hr] at hz
  change -stationaryPerturbation t (a t) (b t) / stationaryFactor (b t) = (b t-b0)/t
  apply (div_eq_div_iff hfn htm.1.ne').2
  linear_combination -hz

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope
