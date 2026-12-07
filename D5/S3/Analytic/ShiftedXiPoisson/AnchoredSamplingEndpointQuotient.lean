/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: The endpoint quadratic sampling gap has a unique worst inner ratio. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Continuous

/-! The unit-scale quadratic cost-gap quotient attains its minimum strictly before the optimal sampling ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient

open Set
open scoped Interval
open private reciprocal_derivatives_at endpointSecondDerivative
  from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

private def third (x : ℝ) : ℝ :=
  let u := x⁻¹
  let j := (1-x)⁻¹
  let s := (Real.sqrt (1-x))⁻¹
  show ℝ from -24*u^5 - (9/2)*u^4 + 6*j^4 - 24*u^5*s +
    9*u^4*s^3 - (9/2)*u^3*s^5 + (15/8)*u^2*s^7

private def fourth (x : ℝ) : ℝ :=
  let u := x⁻¹
  let j := (1-x)⁻¹
  let s := (Real.sqrt (1-x))⁻¹
  120*u^6 + 18*u^5 + 24*j^5 +
    u^2*s*(120*u^4 - 48*u^3*s^2 + 27*u^2*s^4 - 15*u*s^6 + (105/16)*s^8)

private theorem hasDerivAt_third {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt third (fourth x) x := by
  rcases reciprocal_derivatives_at hx with ⟨du, dj, ds⟩
  have h₁ := (du.pow 5).const_mul (-24 : ℝ)
  have h₂ := (du.pow 4).const_mul (9/2 : ℝ)
  have h₃ := (dj.pow 4).const_mul (6 : ℝ)
  have h₄ := ((du.pow 5).mul ds).const_mul (24 : ℝ)
  have h₅ := ((du.pow 4).mul (ds.pow 3)).const_mul (9 : ℝ)
  have h₆ := ((du.pow 3).mul (ds.pow 5)).const_mul (9/2 : ℝ)
  have h₇ := ((du.pow 2).mul (ds.pow 7)).const_mul (15/8 : ℝ)
  convert ((((((h₁.sub h₂).add h₃).sub h₄).add h₅).sub h₆).add h₇) using 1
  · ext r
    simp only [third, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · simp only [fourth, Pi.pow_apply]
    ring

private theorem hasDerivAt_second {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt endpointSecondDerivative (third x) x := by
  rcases reciprocal_derivatives_at hx with ⟨du, dj, ds⟩
  have h₁ := ((du.pow 4).const_mul (6 : ℝ)).mul (dj.add ds)
  have h₂ := ((du.pow 3).const_mul (4 : ℝ)).mul ((dj.pow 2).add ((ds.pow 3).div_const (2 : ℝ)))
  have h₃ := (du.pow 2).mul (((dj.pow 3).const_mul (2 : ℝ)).add ((ds.pow 5).const_mul (3/4 : ℝ)))
  have h₄ := (du.pow 3).div_const (2 : ℝ)
  convert (((h₁.sub h₂).add h₃).sub h₄).sub_const (128 : ℝ) using 1
  · ext r
    simp only [endpointSecondDerivative, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · simp only [third, Pi.pow_apply, Pi.add_apply]
    have hrecip :
        -24*(x⁻¹)^5*((1-x)⁻¹) + 18*(x⁻¹)^4*((1-x)⁻¹)^2 -
          12*(x⁻¹)^3*((1-x)⁻¹)^3 + 6*(x⁻¹)^2*((1-x)⁻¹)^4 =
          -24*(x⁻¹)^5 - 6*(x⁻¹)^4 + 6*((1-x)⁻¹)^4 := by
      field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
      ring
    linear_combination -hrecip

private theorem mixedFourthNonnegative (u s : ℝ) :
    0 ≤ 120 * u^4 - 48 * u^3 * s^2 + 27 * u^2 * s^4 -
      15 * u * s^6 + (105 / 16) * s^8 := by
  have h₁ : 0 ≤ (5 * s^2 - 24 * u)^2 / 5 * u^2 := by positivity
  have h₂ : 0 ≤ (24 / 5 : ℝ) * u^4 := by positivity
  have h₃ : 0 ≤ (44 * u - 15 * s^2)^2 / 88 * s^4 := by positivity
  have h₄ : 0 ≤ (705 / 176 : ℝ) * s^8 := by positivity
  nlinarith only [h₁, h₂, h₃, h₄]

private theorem thirdAtVPos : 0 < third (1491/2116 : ℝ) := by
  unfold third
  rw [show 1 - (1491/2116 : ℝ) = (25/46)^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25/46)]
  norm_num


private theorem fourth_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < fourth x := by
  have hu : 0 < x⁻¹ := inv_pos.mpr hx.1
  have hj : 0 < (1-x)⁻¹ := inv_pos.mpr (sub_pos.mpr hx.2)
  have hs : 0 < (Real.sqrt (1-x))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hx.2))
  unfold fourth
  dsimp only
  have hm := mixedFourthNonnegative (x⁻¹) ((Real.sqrt (1-x))⁻¹)
  have hmix := mul_nonneg (show 0 ≤ (x⁻¹)^2 * (Real.sqrt (1-x))⁻¹ by positivity) hm
  have hpos : 0 < 120*(x⁻¹)^6 + 18*(x⁻¹)^5 + 24*((1-x)⁻¹)^5 := by positivity
  exact add_pos_of_pos_of_nonneg hpos hmix

private theorem third_strictMono : StrictMonoOn third (Ioo (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · exact fun x hx => (hasDerivAt_third hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hasDerivAt_third (interior_subset hx)).deriv]
    exact fourth_pos (interior_subset hx)

private theorem endpointSecond_strictConvex :
    StrictConvexOn ℝ (Ioo (0 : ℝ) 1) endpointSecondDerivative := by
  have hmono : StrictMonoOn (deriv endpointSecondDerivative) (Ioo 0 1) :=
    third_strictMono.congr fun x hx => (hasDerivAt_second hx).deriv.symm
  exact (hmono.mono interior_subset).strictConvexOn_of_deriv (convex_Ioo ..)
    (fun x hx => (hasDerivAt_second hx).continuousAt.continuousWithinAt)

private theorem endpointSecond_atV : (10 : ℝ) < endpointSecondDerivative (1491/2116) := by
  unfold endpointSecondDerivative
  rw [show 1 - (1491/2116 : ℝ) = (25/46)^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25/46)]
  norm_num

private theorem endpointSecond_large {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hva : (1491/2116 : ℝ) ≤ a) : 10 < endpointSecondDerivative a := by
  rcases hva.eq_or_lt with h | hva
  · rw [← h]
    exact endpointSecond_atV
  have hv : (1491/2116 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hmono : StrictMonoOn endpointSecondDerivative (Icc (1491/2116) a) := by
    have hsub : Icc (1491/2116 : ℝ) a ⊆ Ioo 0 1 :=
      Icc_subset_Ioo hv.1 ha.2
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun x hx => (hasDerivAt_second (hsub hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hasDerivAt_second (hsub hx')).deriv]
      exact thirdAtVPos.trans_le (third_strictMono.monotoneOn hv (hsub hx') hx'.1)
  exact endpointSecond_atV.trans (hmono (left_mem_Icc.mpr hva.le) (right_mem_Icc.mpr hva.le) hva)


private theorem weightedIntegral_strictConvex {g : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ Ioo 0 1) (hg : StrictConvexOn ℝ (Ioo 0 1) g)
    (hcont : ContinuousOn g (Ioo 0 1)) :
    StrictConvexOn ℝ (Ioo 0 1)
      (fun r => ∫ s in (0:ℝ)..1, (1-s) * g ((1-s)*a+s*r)) := by
  let f (r s : ℝ) := (1-s) * g ((1-s)*a+s*r)
  have harg {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Icc 0 1) :
      (1-s)*a+s*r ∈ Ioo 0 1 :=
    (convex_Ioo ..) ha hr (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hf {r : ℝ} (hr : r ∈ Ioo 0 1) : ContinuousOn (f r) (Icc 0 1) := by
    unfold f
    apply ContinuousOn.mul
    · fun_prop
    exact hcont.comp (by fun_prop) (fun _ hs => harg hr hs)
  refine ⟨convex_Ioo .., ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  have hz : p*x+q*y ∈ Ioo 0 1 := hg.1 hx hy hp.le hq.le hpq
  have hcmp {s : ℝ} (hs : s ∈ Icc 0 1) (hs0 : 0 < s) :
      g ((1-s)*a+s*(p*x+q*y)) < p*g ((1-s)*a+s*x)+q*g ((1-s)*a+s*y) := by
    have hne : (1-s)*a+s*x ≠ (1-s)*a+s*y := by
      intro he
      apply hxy
      apply mul_left_cancel₀ hs0.ne'
      linarith
    have he : (1-s)*a+s*(p*x+q*y) =
        p*((1-s)*a+s*x)+q*((1-s)*a+s*y) := by linear_combination -((1-s)*a)*hpq
    rw [he]
    exact hg.2 (harg hx hs) (harg hy hs) hne hp hq hpq
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0:ℝ)) (b := 1) zero_lt_one (hf hz) (((hf hx).const_mul p).add ((hf hy).const_mul q))
    (by
      intro s hs
      have hs' : s ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hs
      dsimp [f]
      calc
        _ ≤ (1-s) * (p*g ((1-s)*a+s*x)+q*g ((1-s)*a+s*y)) :=
          mul_le_mul_of_nonneg_left (hcmp hs' hs.1).le (sub_nonneg.mpr hs.2)
        _ = _ := by ring)
    (by
      refine ⟨1/2, by constructor <;> norm_num, ?_⟩
      dsimp [f]
      calc
        _ < (1-1/2) * (p*g ((1-1/2)*a+(1/2)*x)+q*g ((1-1/2)*a+(1/2)*y)) :=
          mul_lt_mul_of_pos_left (hcmp (by constructor <;> norm_num) (by norm_num)) (by norm_num)
        _ = _ := by ring)
  simp only [Pi.add_apply] at hstrict
  rw [intervalIntegral.integral_add (((hf hx).const_mul p).intervalIntegrable_of_Icc zero_le_one)
    (((hf hy).const_mul q).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hstrict
  exact hstrict


private theorem stationary_quotient_eq_integral {f : ℝ → ℝ} {a r : ℝ}
    (hneq : r ≠ a) (hreg : ∀ x ∈ [[a,r]], ContDiffAt ℝ 2 f x)
    (ha : deriv f a = 0) :
    (f r - f a)/(r-a)^2 = ∫ s in (0:ℝ)..1, (1-s)*iteratedDeriv 2 f ((1-s)*a+s*r) := by
  have hn := sub_ne_zero.mpr hneq
  have hu : UniqueDiffOn ℝ [[a,r]] := uniqueDiffOn_uIcc hneq.symm
  have ht := taylor_integral_remainder (n := 1) (f := f) (x₀ := a) (x := r)
    (fun x hx => (hreg x hx).contDiffWithinAt)
  have hpol : taylorWithinEval f 1 [[a,r]] a r = f a := by
    have hdiff : UniqueDiffWithinAt ℝ [[a,r]] a := hu a left_mem_uIcc
    have hda : DifferentiableAt ℝ f a := (hreg a left_mem_uIcc).differentiableAt (by norm_num)
    change taylorWithinEval f (0+1) [[a,r]] a r = f a
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp [iteratedDerivWithin_one, hda.derivWithin hdiff, ha]
  rw [hpol] at ht
  have hchange :
      (∫ x in a..r, ((r-x)^1 / ↑(Nat.factorial 1)) • iteratedDerivWithin 2 f [[a,r]] x) =
      (r-a) ^ 2 * (∫ s in (0:ℝ)..1, (1-s)*iteratedDeriv 2 f ((1-s)*a+s*r)) := by
    calc
      _ = ∫ x in a..r, (r-x)*iteratedDeriv 2 f x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hreg x hx) hx]
        simp
      _ = (r-a) * (∫ s in (0:ℝ)..1, (r-((r-a)*s+a))*iteratedDeriv 2 f ((r-a)*s+a)) := by
        simpa [smul_eq_mul] using
          (intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
            (fun x => (r-x)*iteratedDeriv 2 f x) (r-a) a).symm
      _ = (r-a) ^ 2 * (∫ s in (0:ℝ)..1, (1-s)*iteratedDeriv 2 f ((1-s)*a+s*r)) := by
        have he :
            (∫ s in (0:ℝ)..1, (r-((r-a)*s+a))*iteratedDeriv 2 f ((r-a)*s+a)) =
            ∫ s in (0:ℝ)..1, (r-a)*((1-s)*iteratedDeriv 2 f ((1-s)*a+s*r)) := by
          apply intervalIntegral.integral_congr
          intro s hs
          dsimp only
          rw [show (r-a)*s+a = (1-s)*a+s*r by ring]
          ring
        rw [he, intervalIntegral.integral_const_mul]
        ring
  rw [hchange] at ht
  exact (div_eq_iff (pow_ne_zero _ hn)).2 (by simpa [mul_comm] using ht)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost legalRatios normalize_minimizer endpoint_coefficient_69_fails three_design_uniform_quadratic_gap)
open private endpointResidual endpointFirstDerivative hasDerivAt_endpointResidual
  hasDerivAt_endpointFirstDerivative samplingCost_normalize
  from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

private theorem hasDerivAt_F {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (normalizedCost 1) (endpointFirstDerivative x + 128*x) x := by
  have h := (hasDerivAt_endpointResidual hx).fun_add (((hasDerivAt_id x).pow 2).const_mul (64 : ℝ))
  convert h using 1
  · ext r
    change normalizedCost 1 r = normalizedCost 1 r - 64*r^2 + 64*r^2
    ring
  · change endpointFirstDerivative x + 128*x =
      endpointFirstDerivative x + 64*(2*x^(2-1)*1)
    ring

private theorem F_second_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (normalizedCost 1) x = endpointSecondDerivative x + 128 := by
  have he : (fun y => endpointFirstDerivative y + 128*y) =ᶠ[nhds x] deriv (normalizedCost 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_F hy).deriv.symm
  have h := (hasDerivAt_endpointFirstDerivative hx).fun_add ((hasDerivAt_id x).const_mul (128 : ℝ))
  rw [show iteratedDeriv 2 (normalizedCost 1) x = deriv (deriv (normalizedCost 1)) x by
    simp [iteratedDeriv_eq_iterate, Function.iterate_succ_apply'] ]
  simpa using (h.congr_of_eventuallyEq he.symm).deriv

private theorem F_smooth {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (normalizedCost 1) x := by
  unfold normalizedCost
  simp only [one_mul]
  have h₁ : x ≠ 0 := hx.1.ne'
  have h₂ : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h₃ : x^2*(1-x) ≠ 0 := mul_ne_zero (pow_ne_zero _ h₁) h₂
  have h₄ : (4:ℝ)*x ≠ 0 := mul_ne_zero (by norm_num) h₁
  fun_prop

/-- The quadratic cost increase from a stationary point, extended by half the curvature. -/
def quadraticGapQuotient (f : ℝ → ℝ) (a r : ℝ) : ℝ :=
  if r = a then iteratedDeriv 2 f a / 2 else (f r - f a) / (r-a)^2

private abbrev gapQuotient (a r : ℝ) : ℝ :=
  quadraticGapQuotient (normalizedCost 1) a r

private theorem gapQuotient_eq_integral {a r : ℝ} (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hstat : deriv (normalizedCost 1) a = 0) :
    gapQuotient a r =
      ∫ s in (0:ℝ)..1, (1-s)*(endpointSecondDerivative ((1-s)*a+s*r)+128) := by
  by_cases hra : r = a
  · subst r
    rw [gapQuotient, quadraticGapQuotient, ite_eq_left rfl, F_second_eq ha]
    have hconst :
        (∫ s in (0:ℝ)..1, (1-s)*(endpointSecondDerivative ((1-s)*a+s*a)+128)) =
        ∫ s in (0:ℝ)..1, (1-s)*(endpointSecondDerivative a+128) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [show (1-s)*a+s*a = a by ring]
    rw [hconst, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub]
    · norm_num [integral_id]
      ring
    · exact continuous_const.intervalIntegrable ..
    · exact continuous_id.intervalIntegrable ..
  · rw [gapQuotient, quadraticGapQuotient, ite_eq_right hra]
    have hu : [[a,r]] ⊆ Ioo (0:ℝ) 1 :=
      fun _ hx => ⟨(lt_min ha.1 hr.1).trans_le hx.1, hx.2.trans_lt (max_lt ha.2 hr.2)⟩
    rw [stationary_quotient_eq_integral hra (fun x hx => F_smooth (hu hx)) hstat]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le zero_le_one] at hs
    have hz : (1-s)*a+s*r ∈ Ioo (0:ℝ) 1 :=
      (convex_Ioo ..) ha hr (sub_nonneg.mpr hs.2) hs.1 (by ring)
    rw [F_second_eq hz]

private theorem gapQuotient_strictConvex {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hstat : deriv (normalizedCost 1) a = 0) :
    StrictConvexOn ℝ (Ioo 0 1) (gapQuotient a) := by
  have hc : StrictConvexOn ℝ (Ioo 0 1) (fun x => endpointSecondDerivative x + 128) :=
    endpointSecond_strictConvex.add_const 128
  have hcont := hc.convexOn.continuousOn isOpen_Ioo
  exact (weightedIntegral_strictConvex ha hc hcont).congr (fun _ hr => (gapQuotient_eq_integral ha hr hstat).symm)


private theorem testPoint_lt_minimizer {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hmin : IsMinOn (normalizedCost 1) (Ioo 0 1) a) : (1491/2116 : ℝ) < a := by
  let v : ℝ := 1491/2116
  have hv : v ∈ Ioo (0:ℝ) 1 := by norm_num [v]
  have hneg : endpointFirstDerivative v + 128*v < 0 := by
    unfold endpointFirstDerivative
    rw [show 1-v = (25/46:ℝ)^2 by norm_num [v],
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25/46)]
    norm_num [v]
  change v < a
  by_contra! h
  rcases h.lt_or_eq with hav | hav
  · have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
    have hs :=
      (D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.normalizedCost_strictConvex ht).convexOn.slope_le_of_hasDerivAt
        ha hv hav (hasDerivAt_F hv)
    rw [slope_def_field] at hs
    exact hneg.not_ge ((div_nonneg (sub_nonneg.mpr (hmin hv)) (sub_pos.mpr hav).le).trans hs)
  · have hz := (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
    rw [hav, (hasDerivAt_F hv).deriv] at hz
    exact hneg.ne hz

private theorem gapQuotient_right {a r : ℝ} (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hvr : (1491/2116 : ℝ) ≤ r) (hmin : IsMinOn (normalizedCost 1) (Ioo 0 1) a) :
    69 < gapQuotient a r := by
  rw [gapQuotient_eq_integral ha hr (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero]
  let z (s : ℝ) := (1-s)*a+s*r
  let g (s : ℝ) := (1-s)*(endpointSecondDerivative (z s)+128)
  have harg {s : ℝ} (hs : s ∈ Icc 0 1) : z s ∈ Ioo 0 1 :=
    (convex_Ioo ..) ha hr (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hlarge {s : ℝ} (hs : s ∈ Icc 0 1) : 10 < endpointSecondDerivative (z s) := by
    have hav := (testPoint_lt_minimizer ha hmin).le
    have hvz : (1491/2116 : ℝ) ≤ z s := by
      dsimp [z]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hav),
        mul_nonneg hs.1 (sub_nonneg.mpr hvr)]
    exact endpointSecond_large (harg hs) hvz
  have hcont : ContinuousOn g (Icc 0 1) := by
    unfold g
    apply ContinuousOn.mul
    · fun_prop
    exact ((endpointSecond_strictConvex.convexOn.continuousOn isOpen_Ioo).comp
      (by unfold z; fun_prop) (fun _ hs => harg hs)).add continuousOn_const
  have hc : (∫ s in (0:ℝ)..1, (1-s)*138) = 69 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub]
    · norm_num [integral_id]
    · exact continuous_const.intervalIntegrable ..
    · exact continuous_id.intervalIntegrable ..
  rw [← hc]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by fun_prop) hcont
  · intro s hs
    exact mul_le_mul_of_nonneg_left (by linarith [hlarge (Ioc_subset_Icc_self hs)]) (sub_nonneg.mpr hs.2)
  · have hs : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    refine ⟨1/2, hs, ?_⟩
    exact mul_lt_mul_of_pos_left (by linarith [hlarge hs]) (by norm_num)

private theorem F_endpoint_lower {x : ℝ} (hx : x ∈ Ioo 0 1) :
    1/x ≤ normalizedCost 1 x ∧ 1/(1-x) ≤ normalizedCost 1 x := by
  have h₁ := hx.1
  have h₂ := sub_pos.mpr hx.2
  have hbound :
      1/x^2 + 3/(4*x) + 1/(1-x) ≤ normalizedCost 1 x := by
    unfold normalizedCost
    simp only [one_mul]
    have hpartial : 1/x^2 + 3/(4*x) + 1/(1-x) = 1/(x^2*(1-x)) - 1/(4*x) := by
      field_simp [h₁.ne', h₂.ne']
      ring
    rw [hpartial]
    exact sub_le_sub_right
      (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1-x)]) (by positivity)) _
  have hinv : 1/x ≤ 1/x^2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [mul_nonneg h₁.le h₂.le])
  refine ⟨hinv.trans (le_trans ?_ hbound), le_trans ?_ hbound⟩
  · have h₃ : 0 ≤ 3/(4*x) := by positivity
    have h₄ : 0 ≤ 1/(1-x) := by positivity
    linarith
  · have h₃ : 0 ≤ 3/(4*x) := by positivity
    have h₄ : 0 ≤ 1/x^2 := by positivity
    linarith

private theorem gapQuotient_exists_unique_min {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hmin : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hwitness : ∃ r ∈ Ioo 0 1, gapQuotient a r < 69) :
    ∃! b, b ∈ Ioo (0:ℝ) (1491/2116) ∧ IsMinOn (gapQuotient a) (Ioo 0 1) b ∧ gapQuotient a b < 69 := by
  let Q := gapQuotient a
  let M := max 4 (normalizedCost 1 a + 69)
  have hM : (0:ℝ) < M := (by norm_num : (0:ℝ) < 4).trans_le (le_max_left ..)
  let e := 1/M
  have he : 0 < e := by dsimp [e]; positivity
  have hc : Icc e (1-e) ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo he (by linarith)
  have hsub {x : ℝ} (hx : x ∈ Ioo 0 1) (hq : Q x ≤ 69) : x ∈ Icc e (1-e) := by
    have hxa : x ≠ a := by
      intro heq
      subst x
      exact (gapQuotient_right ha ha (testPoint_lt_minimizer ha hmin).le hmin).not_ge hq
    have hdist : (x-a)^2 ≤ 1 := by
      have hl : -1 ≤ x-a := by linarith [hx.1, ha.2]
      have hu : x-a ≤ 1 := by linarith [hx.2, ha.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    change gapQuotient a x ≤ 69 at hq
    rw [gapQuotient, quadraticGapQuotient, ite_eq_right hxa, div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxa))] at hq
    have hFM : normalizedCost 1 x ≤ M := by
      exact (by linarith : normalizedCost 1 x ≤ normalizedCost 1 a + 69).trans (le_max_right ..)
    obtain ⟨hl, hr⟩ := F_endpoint_lower hx
    have hL := (div_le_iff₀ hx.1).mp (hl.trans hFM)
    have hR := (div_le_iff₀ (sub_pos.mpr hx.2)).mp (hr.trans hFM)
    exact ⟨(div_le_iff₀ hM).2 (by simpa [mul_comm] using hL), by
      have hr' : e ≤ 1-x := (div_le_iff₀ hM).2 (by simpa [mul_comm] using hR)
      linarith⟩
  obtain ⟨r, hr, hqr⟩ := hwitness
  have hrc := hsub hr hqr.le
  have hcv := gapQuotient_strictConvex ha (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hcont := hcv.convexOn.continuousOn isOpen_Ioo
  obtain ⟨b, hb, hbmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, hrc⟩ (hcont.mono hc)
  have hb0 := hc hb
  have hqb : Q b < 69 := (hbmin hrc).trans_lt hqr
  have hbmin' : IsMinOn Q (Ioo 0 1) b := by
    intro x hx
    by_cases hqx : Q x ≤ 69
    · exact hbmin (hsub hx hqx)
    · exact hqb.le.trans (le_of_not_ge hqx)
  have hba : b < (1491/2116 : ℝ) := by
    by_contra! h
    exact (gapQuotient_right ha hb0 h hmin).not_ge hqb.le
  refine ⟨b, ⟨⟨hb0.1,hba⟩, hbmin', hqb⟩, ?_⟩
  intro y hy
  exact hcv.eq_of_isMinOn hy.2.1 hbmin' ⟨hy.1.1, hy.1.2.trans (by norm_num)⟩ hb0


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling (threeDesignCost)

/-- The endpoint quotient is strictly convex and its unique minimum lies below the cost-minimizing ratio. -/
theorem endpoint_gap_quotient_unique :
    let profile := normalizedCost 1
    let cost (z : ℝ × ℝ) := threeDesignCost 1 z.1 z.2
    ∃ a ∈ Ioo (2/3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a,1)) ∧
      (1491/2116 : ℝ) < a ∧ StrictConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient profile a) ∧
      ∃! b, b ∈ Ioo (0 : ℝ) (1491/2116) ∧ IsMinOn (quadraticGapQuotient profile a) (Ioo 0 1) b ∧
        quadraticGapQuotient profile a b ∈ Ico (64 : ℝ) 69 := by
  obtain ⟨a, ha, hu, r, hr, hcost⟩ := endpoint_coefficient_69_fails
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have ha0 : a ∈ Ioo 0 1 := ⟨by linarith [ha.1], ha.2⟩
  have hmin := normalize_minimizer ht ha0 ((hu (a,1)).2 rfl).2
  have hra : r ≠ a := by
    intro h
    subst r
    simp at hcost
  have hgap : gapQuotient a r < 69 := by
    change threeDesignCost 1 r 1 < threeDesignCost 1 a 1 + 69 * (8-2*1) * (r-a)^2 at hcost
    rw [samplingCost_normalize ht hr, samplingCost_normalize ht ha0] at hcost
    rw [gapQuotient, quadraticGapQuotient, ite_eq_right hra, div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hra))]
    linarith
  have hva := testPoint_lt_minimizer ha0 hmin
  obtain ⟨b, ⟨hb, hbmin, hbu⟩, huniq⟩ := gapQuotient_exists_unique_min ha0 hmin ⟨r, hr, hgap⟩
  obtain ⟨a', _, hu', hlower⟩ := three_design_uniform_quadratic_gap ht
  have hea : a = a' := congrArg Prod.fst ((hu' (a,1)).mp ((hu (a,1)).mpr rfl))
  subst a'
  have hb0 : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1, hb.2.trans (by norm_num)⟩
  have hba := hb.2.trans hva
  have hlo : 64 ≤ gapQuotient a b := by
    have h := hlower b 1 hb.1 hb0.2 le_rfl
    change threeDesignCost 1 a 1 + 64*(8-2*1)*(b/1-a)^2 ≤ 1^3*threeDesignCost 1 b 1 at h
    rw [samplingCost_normalize ht ha0, samplingCost_normalize ht hb0] at h
    rw [gapQuotient, quadraticGapQuotient, ite_eq_right hba.ne, le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne))]
    norm_num at h
    linarith
  refine ⟨a, ha, hu, hva,
    gapQuotient_strictConvex ha0 (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha0)).deriv_eq_zero,
    b, ⟨hb, hbmin, ⟨hlo,hbu⟩⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1, hy.2.1, hy.2.2.2⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
