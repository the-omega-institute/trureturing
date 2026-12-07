/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: The endpoint quadratic sampling gap has a unique worst inner ratio. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Continuous

/-! The unit-scale quadratic cost-gap quotient attains its minimum strictly before the optimal sampling ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient

open Set
open scoped Interval
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (reciprocal_derivatives_at endpointSecondDerivative)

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
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (endpointFirstDerivative hasDerivAt_endpointResidual
    hasDerivAt_endpointFirstDerivative samplingCost_normalize)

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

private theorem quadraticGapQuotient_eq_integral {f : ℝ → ℝ} {a r : ℝ}
    (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hreg : ∀ x ∈ Ioo 0 1, ContDiffAt ℝ 2 f x) (hstat : deriv f a = 0) :
    quadraticGapQuotient f a r =
      ∫ s in (0:ℝ)..1, (1-s)*iteratedDeriv 2 f ((1-s)*a+s*r) := by
  by_cases hra : r = a
  · subst r
    rw [quadraticGapQuotient, ite_eq_left rfl]
    have hconst :
        (∫ s in (0:ℝ)..1, (1-s)*iteratedDeriv 2 f ((1-s)*a+s*a)) =
        ∫ s in (0:ℝ)..1, (1-s)*iteratedDeriv 2 f a := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [show (1-s)*a+s*a = a by ring]
    rw [hconst, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub]
    · norm_num [integral_id]
      ring
    · exact continuous_const.intervalIntegrable ..
    · exact continuous_id.intervalIntegrable ..
  · rw [quadraticGapQuotient, ite_eq_right hra]
    have hu : [[a,r]] ⊆ Ioo 0 1 :=
      fun _ hx => ⟨(lt_min ha.1 hr.1).trans_le hx.1, hx.2.trans_lt (max_lt ha.2 hr.2)⟩
    exact stationary_quotient_eq_integral hra
      (fun x hx => hreg x (hu hx)) hstat

private abbrev gapQuotient (a r : ℝ) : ℝ :=
  quadraticGapQuotient (normalizedCost 1) a r

private theorem gapQuotient_eq_integral {a r : ℝ} (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hstat : deriv (normalizedCost 1) a = 0) :
    gapQuotient a r =
      ∫ s in (0:ℝ)..1, (1-s)*(endpointSecondDerivative ((1-s)*a+s*r)+128) := by
  rw [gapQuotient, quadraticGapQuotient_eq_integral ha hr (fun _ hx => F_smooth hx) hstat]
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

private theorem scaleCost_reciprocal_lower {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ Ioo 0 1) :
    1/x ≤ normalizedCost t x ∧ 1/(1-x) ≤ normalizedCost t x := by
  have h₁ := hx.1
  have h₂ := sub_pos.mpr hx.2
  have hbound : 1/x^2 + 3/(4*x) + 1/(1-x) ≤ normalizedCost t x := by
    unfold normalizedCost
    have hpartial : 1/x^2 + 3/(4*x) + 1/(1-x) =
      1/(x^2*(1-x)) - 1/(4*x) := by
      field_simp [h₁.ne', h₂.ne']
      ring
    rw [hpartial]
    exact sub_le_sub
      (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1-t*x)]) (by positivity))
      (div_le_div_of_nonneg_right ht (by positivity))
  have hinv : 1/x ≤ 1/x^2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [mul_nonneg h₁.le h₂.le])
  have h₃ : 0 ≤ 3/(4*x) := by positivity
  have h₄ : 0 ≤ 1/x^2 := by positivity
  have h₅ : 0 ≤ 1/(1-x) := by positivity
  constructor
  · refine hinv.trans ?_
    exact (show 1/x^2 ≤ 1/x^2 + 3/(4*x) + 1/(1-x) by linarith).trans hbound
  · exact (show 1/(1-x) ≤ 1/x^2 + 3/(4*x) + 1/(1-x) by linarith).trans hbound

private theorem F_endpoint_lower {x : ℝ} (hx : x ∈ Ioo 0 1) :
    1/x ≤ normalizedCost 1 x ∧ 1/(1-x) ≤ normalizedCost 1 x :=
  scaleCost_reciprocal_lower le_rfl hx

private theorem scaleGap_exists_unique {t a : ℝ}
    (ha : a ∈ Ioo 0 1)
    (hcv : StrictConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient (normalizedCost t) a))
    (hreciprocal : ∀ x ∈ Ioo 0 1, 1/x ≤ normalizedCost t x ∧ 1/(1-x) ≤ normalizedCost t x) :
    ∃! b, b ∈ Ioo (0:ℝ) 1 ∧ IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b := by
  let Q := quadraticGapQuotient (normalizedCost t) a
  let T := max 0 (Q a)
  let M := max 4 (normalizedCost t a + T)
  have hT : 0 ≤ T := le_max_left ..
  have haT : Q a ≤ T := le_max_right ..
  have hM : (0 : ℝ) < M := (by norm_num : (0:ℝ) < 4).trans_le (le_max_left ..)
  let e := min (1/M) (min a (1-a))
  have he : 0 < e := lt_min (by positivity) (lt_min ha.1 (sub_pos.mpr ha.2))
  have hea : e ≤ a := (min_le_right ..).trans (min_le_left ..)
  have heb : e ≤ 1-a := (min_le_right ..).trans (min_le_right ..)
  have h1 : e ≤ 1/M := min_le_left ..
  have hA : a ∈ Icc e (1-e) := ⟨hea, by linarith⟩
  have hc : Icc e (1-e) ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo he (by linarith)
  have hsub {x : ℝ} (hx : x ∈ Ioo 0 1) (hxQ : Q x ≤ T) : x ∈ Icc e (1-e) := by
    by_cases hxa : x=a
    · simpa [hxa] using hA
    have hdist : (x-a)^2 ≤ 1 := by
      have hL : -1 ≤ x-a := by linarith [hx.1,ha.2]
      have hU : x-a ≤ 1 := by linarith [hx.2,ha.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hL)]
    change quadraticGapQuotient (normalizedCost t) a x ≤ T at hxQ
    rw [quadraticGapQuotient, ite_eq_right hxa,
      div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxa))] at hxQ
    have hFB : normalizedCost t x ≤ M :=
      (by linarith only [hxQ,mul_le_mul_of_nonneg_left hdist hT] :
        normalizedCost t x ≤ normalizedCost t a + T).trans (le_max_right ..)
    obtain ⟨hl,hr⟩ := hreciprocal x hx
    have hL := (div_le_iff₀ hx.1).mp (hl.trans hFB)
    have hR := (div_le_iff₀ (sub_pos.mpr hx.2)).mp (hr.trans hFB)
    refine ⟨h1.trans ((div_le_iff₀ hM).2 (by simpa [mul_comm] using hL)), ?_⟩
    have hr' : 1/M ≤ 1-x := (div_le_iff₀ hM).2 (by simpa [mul_comm] using hR)
    linarith [h1.trans hr']
  have hcont := hcv.convexOn.continuousOn isOpen_Ioo
  obtain ⟨b,hb,hbmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,hA⟩ (hcont.mono hc)
  have hb0 := hc hb
  have hqb : Q b ≤ T := (hbmin hA).trans haT
  have hbmin' : IsMinOn Q (Ioo 0 1) b := by
    intro x hx
    by_cases hqx : Q x ≤ T
    · exact hbmin (hsub hx hqx)
    · exact hqb.trans (le_of_not_ge hqx)
  refine ⟨b, ⟨hb0,hbmin'⟩, ?_⟩
  intro z hz
  exact hcv.eq_of_isMinOn hz.2 hbmin' hz.1 hb0

private theorem gapQuotient_exists_unique_min {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hmin : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hwitness : ∃ r ∈ Ioo 0 1, gapQuotient a r < 69) :
    ∃! b, b ∈ Ioo (0:ℝ) (1491/2116) ∧ IsMinOn (gapQuotient a) (Ioo 0 1) b ∧ gapQuotient a b < 69 := by
  have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hcv := gapQuotient_strictConvex ha hstat
  obtain ⟨b, ⟨hb, hbmin⟩, huniq⟩ :=
    scaleGap_exists_unique ha hcv (fun _ hx => F_endpoint_lower hx)
  obtain ⟨r, hr, hqr⟩ := hwitness
  have hqb : gapQuotient a b < 69 := (hbmin hr).trans_lt hqr
  have hba : b < (1491/2116 : ℝ) := by
    by_contra! h
    exact (gapQuotient_right ha hb h hmin).not_ge hqb.le
  refine ⟨b, ⟨⟨hb.1,hba⟩, hbmin, hqb⟩, ?_⟩
  intro y hy
  exact huniq y ⟨⟨hy.1.1, hy.1.2.trans (by norm_num)⟩, hy.2.1⟩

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

/-- The fourth - derivative factor of a product of positive affine powers has a
sum - of - squares decomposition. The slopes, and their weighted sum, may have either sign. -/
private theorem affineReciprocalPower_fourthFactor_lower {ι : Type*}
    (indices : Finset ι) (weight slope : ι → ℝ)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i) (first : ℝ) :
    let second := ∑ i ∈ indices, weight i * slope i ^ 2
    let third := ∑ i ∈ indices, weight i * slope i ^ 3
    let fourth := ∑ i ∈ indices, weight i * slope i ^ 4
    2 * fourth ≤ first ^ 4 + 6 * first ^ 2 * second + 8 * first * third +
      3 * second ^ 2 + 6 * fourth := by
  let second := ∑ i ∈ indices, weight i * slope i ^ 2
  let third := ∑ i ∈ indices, weight i * slope i ^ 3
  let fourth := ∑ i ∈ indices, weight i * slope i ^ 4
  let squares := ∑ i ∈ indices, weight i * (slope i * (first + slope i)) ^ 2
  have hsecond : 0 ≤ second :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hweight i hi) (sq_nonneg _))
  have hfourth : 0 ≤ fourth :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hweight i hi) (by positivity))
  have hsquares : 0 ≤ squares :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hweight i hi) (sq_nonneg _))
  have hdecomp : squares = first ^ 2 * second + 2 * first * third + fourth := by
    dsimp only [squares, second, third, fourth]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change 2 * fourth ≤ first ^ 4 + 6 * first ^ 2 * second + 8 * first * third +
    3 * second ^ 2 + 6 * fourth
  calc
    2 * fourth ≤ first ^ 4 + 2 * first ^ 2 * second + 3 * second ^ 2 + 2 * fourth + 4 * squares := by
      have hn : 0 ≤ first ^ 4 + 2 * first ^ 2 * second + 3 * second ^ 2 + 4 * squares := by positivity
      linarith
    _ = _ := by rw [hdecomp]; ring

open Filter
open scoped Topology

variable {ι : Type*}

private def affineMoment (indices : Finset ι) (weight constant slope : ι → ℝ) (n : ℕ) (r : ℝ) :=
  ∑ i ∈ indices, weight i * (slope i / (constant i + slope i * r)) ^ n

private def affineLog (indices : Finset ι) (weight constant slope : ι → ℝ) (r : ℝ) :=
  -(∑ i ∈ indices, weight i * Real.log (constant i + slope i * r))

private theorem affineMoment_hasDerivAt (indices : Finset ι) (weight constant slope : ι → ℝ)
    (n : ℕ) {r : ℝ} (h : ∀ i ∈ indices, 0 < constant i + slope i * r) :
    HasDerivAt (affineMoment indices weight constant slope (n + 1))
      (-((n : ℝ) + 1) * affineMoment indices weight constant slope (n + 2) r) r := by
  unfold affineMoment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i hi
  have ha : HasDerivAt (fun y : ℝ => constant i + slope i * y) (slope i) r := by
    simpa using (((hasDerivAt_id r).const_mul (slope i)).const_add (constant i))
  let ratio := fun y : ℝ => slope i / (constant i + slope i * y)
  have hratio : HasDerivAt ratio (-(ratio r)^2) r := by
    convert (hasDerivAt_const r (slope i)).div ha (h i hi).ne' using 1
    dsimp [ratio]
    field_simp [(h i hi).ne']
    ring
  have he := (hratio.pow (n + 1)).const_mul (weight i)
  convert he using 1
  change -(↑n + 1) * (weight i * ratio r ^ (n + 2)) =
    weight i * (↑(n + 1) * ratio r ^ (n + 1 - 1) * (-(ratio r)^2))
  rw [Nat.add_sub_cancel, pow_add]
  push_cast
  ring

private theorem affineLog_hasDerivAt (indices : Finset ι) (weight constant slope : ι → ℝ)
    {r : ℝ} (h : ∀ i ∈ indices, 0 < constant i + slope i * r) :
    HasDerivAt (affineLog indices weight constant slope)
      (-affineMoment indices weight constant slope 1 r) r := by
  unfold affineLog affineMoment
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro i hi
  have ha : HasDerivAt (fun y : ℝ => constant i + slope i * y) (slope i) r := by
    simpa using (((hasDerivAt_id r).const_mul (slope i)).const_add (constant i))
  have hd := ((Real.hasDerivAt_log (h i hi).ne').comp r ha).const_mul (weight i)
  convert hd using 1
  simp only [Function.comp_apply]
  ring

private def affinePowerProduct (indices : Finset ι) (weight constant slope : ι → ℝ) (r : ℝ) :=
  Real.exp (affineLog indices weight constant slope r)

private theorem affinePowerProduct_third_eq
    (indices : Finset ι) (weight constant slope : ι → ℝ)
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i ∈ indices, 0 < constant i + slope i * r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let E := affinePowerProduct indices weight constant slope
    let M := affineMoment indices weight constant slope
    iteratedDeriv 3 E r = -(E r * (M 1 r ^ 3 + 3 * (M 1 r * M 2 r) + 2 * M 3 r)) := by
  let E := affinePowerProduct indices weight constant slope
  let M := affineMoment indices weight constant slope
  let d1 (x : ℝ) := -(E x * M 1 x)
  let d2 (x : ℝ) := E x * (M 1 x ^ 2 + M 2 x)
  let d3 (x : ℝ) := -(E x * (M 1 x ^ 3 + 3 * (M 1 x * M 2 x) + 2 * M 3 x))
  have h1 (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt E (d1 x) x := by
    have hh := (affineLog_hasDerivAt indices weight constant slope (h x hx)).exp
    change HasDerivAt (fun y => Real.exp (affineLog indices weight constant slope y)) _ x
    simpa only [d1, E, M, affinePowerProduct, Function.comp_apply, neg_mul, mul_neg, mul_comm] using hh
  have hm (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt (M (n + 1)) (-((n : ℝ) + 1) * M (n + 2) x) x :=
    affineMoment_hasDerivAt indices weight constant slope n (h x hx)
  have h2 (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt d1 (d2 x) x := by
    have hh := ((h1 x hx).fun_mul (hm 0 x hx)).neg
    convert hh using 1
    dsimp [d1, d2]
    norm_num
    ring
  have h3 (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt d2 (d3 x) x := by
    have hh := (h1 x hx).fun_mul (((hm 0 x hx).pow 2).fun_add (hm 1 x hx))
    convert hh using 1
    dsimp [d1, d2, d3]
    norm_num
    ring
  have e1 : EqOn (iteratedDeriv 1 E) d1 (Ioo 0 1) := by
    intro x hx
    rw [iteratedDeriv_one]
    exact (h1 x hx).deriv
  have e2 : EqOn (iteratedDeriv 2 E) d2 (Ioo 0 1) := by
    intro x hx
    rw [iteratedDeriv_succ, (e1.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq]
    exact (h2 x hx).deriv
  have e3 : EqOn (iteratedDeriv 3 E) d3 (Ioo 0 1) := by
    intro x hx
    rw [iteratedDeriv_succ, (e2.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq]
    exact (h3 x hx).deriv
  exact e3 hr
private theorem affinePowerProduct_fourth_nonneg
    (indices : Finset ι) (weight constant slope : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ weight i)
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i ∈ indices, 0 < constant i + slope i * r)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ iteratedDeriv 4 (affinePowerProduct indices weight constant slope) r ∧
    ((∃ i ∈ indices, 0 < weight i ∧ slope i ≠ 0) →
      0 < iteratedDeriv 4 (affinePowerProduct indices weight constant slope) r) := by
  let E := affinePowerProduct indices weight constant slope
  let M := affineMoment indices weight constant slope
  let d1 (x : ℝ) := -(E x * M 1 x)
  let d3 (x : ℝ) := -(E x * (M 1 x ^ 3 + 3 * (M 1 x * M 2 x) + 2 * M 3 x))
  let d4 (x : ℝ) := E x * (M 1 x ^ 4 + 6 * M 1 x ^ 2 * M 2 x +
    8 * M 1 x * M 3 x + 3 * M 2 x ^ 2 + 6 * M 4 x)
  have h1 (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt E (d1 x) x := by
    have hh := (affineLog_hasDerivAt indices weight constant slope (h x hx)).exp
    change HasDerivAt (fun y => Real.exp (affineLog indices weight constant slope y)) _ x
    simpa only [d1, E, M, affinePowerProduct, Function.comp_apply, neg_mul, mul_neg, mul_comm] using hh
  have hm (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt (M (n + 1)) (-((n : ℝ) + 1) * M (n + 2) x) x :=
    affineMoment_hasDerivAt indices weight constant slope n (h x hx)
  have h4 (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt d3 (d4 x) x := by
    have hp := (((hm 0 x hx).pow 3).fun_add
      (((hm 0 x hx).fun_mul (hm 1 x hx)).const_mul 3)).fun_add ((hm 2 x hx).const_mul 2)
    have hh := ((h1 x hx).fun_mul hp).neg
    convert hh using 1
    dsimp [d1, d3, d4]
    norm_num
    ring
  have e3 : EqOn (iteratedDeriv 3 E) d3 (Ioo 0 1) :=
    fun _ hx => affinePowerProduct_third_eq indices weight constant slope h hx
  rw [iteratedDeriv_succ, (e3.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2)).deriv_eq, (h4 r hr).deriv]
  have hE : 0 < E r := Real.exp_pos _
  have hFactor := affineReciprocalPower_fourthFactor_lower
    indices weight (fun i => slope i / (constant i + slope i * r)) hw (M 1 r)
  change 2 * M 4 r ≤ M 1 r ^ 4 + 6 * M 1 r ^ 2 * M 2 r +
    8 * M 1 r * M 3 r + 3 * M 2 r ^ 2 + 6 * M 4 r at hFactor
  have hnonnegative : ∀ i ∈ indices,
      0 ≤ weight i * (slope i / (constant i + slope i * r)) ^ 4 :=
    fun i hi => mul_nonneg (hw i hi) (by positivity)
  refine ⟨mul_nonneg hE.le ((mul_nonneg (by norm_num) (Finset.sum_nonneg hnonnegative)).trans hFactor), ?_⟩
  rintro ⟨i, hi, hwi, hsi⟩
  have hmoment : 0 < M 4 r := by
    apply Finset.sum_pos' hnonnegative
    refine ⟨i, hi, mul_pos hwi ?_⟩
    have hratio : slope i / (constant i + slope i * r) ≠ 0 := div_ne_zero hsi (h r hr i hi).ne'
    rw [show 4 = 2 * 2 by norm_num, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hratio)
  exact mul_pos hE ((mul_pos (by norm_num) hmoment).trans_le hFactor)
private theorem affinePowerProduct_contDiffAt (indices : Finset ι) (weight constant slope : ι → ℝ)
    {r : ℝ} (h : ∀ i ∈ indices, 0 < constant i + slope i * r) :
    ContDiffAt ℝ 4 (affinePowerProduct indices weight constant slope) r := by
  unfold affinePowerProduct affineLog
  apply ContDiffAt.exp
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro i hi
  have ha : ContDiffAt ℝ 4 (fun y : ℝ => constant i + slope i * y) r := by fun_prop
  exact contDiffAt_const.mul (ha.log (h i hi).ne')

private def aff3 (t a b c : ℝ) := affinePowerProduct
  (Finset.univ : Finset (Fin 3)) ![a,b,c] ![(0 : ℝ),1,1] ![(1 : ℝ),-1,-t]
private theorem aff3_base_pos {t : ℝ} (ht : t ≤ 1) {r : ℝ} (hr : r ∈ Ioo 0 1)
    (i : Fin 3) : 0 < (![0,1,1] : Fin 3 → ℝ) i + (![1,-1,-t] : Fin 3 → ℝ) i * r := by
  fin_cases i
  · simpa using hr.1
  · simpa using sub_pos.mpr hr.2
  · simpa using (sub_pos.mpr ((mul_le_of_le_one_left hr.1.le ht).trans_lt hr.2) : 0 < 1 - t * r)
private theorem aff3_properties {t a b c : ℝ} (ht : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ContDiffAt ℝ 4 (aff3 t a b c) r ∧ 0 ≤ iteratedDeriv 4 (aff3 t a b c) r ∧
      (0 < a → 0 < iteratedDeriv 4 (aff3 t a b c) r) := by
  have hw (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ (![a,b,c] : Fin 3 → ℝ) i := by
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
  have hs := affinePowerProduct_contDiffAt Finset.univ ![a,b,c] ![(0 : ℝ),1,1]
    ![(1 : ℝ),-1,-t] (fun i _ => aff3_base_pos ht hr i)
  have hder := affinePowerProduct_fourth_nonneg Finset.univ ![a,b,c] ![(0 : ℝ),1,1]
    ![(1 : ℝ),-1,-t] hw (fun x hx i _ => aff3_base_pos ht hx i) hr
  refine ⟨hs, hder.1, fun ha' => hder.2 ?_⟩
  exact ⟨0, Finset.mem_univ _, by simpa using ha', by simp⟩
private theorem aff3_eval (t a b c r : ℝ) :
    aff3 t a b c r = Real.exp (-(a * Real.log r)) * Real.exp (-(b * Real.log (1 - r))) *
      Real.exp (-(c * Real.log (1 - t * r))) := by
  unfold aff3 affinePowerProduct affineLog
  simp [Fin.sum_univ_three, sub_eq_add_neg, ← Real.exp_add]
  ring_nf

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)

private def positiveCostPieces (t r : ℝ) :=
  aff3 t 2 0 0 r + (1 - t / 4) * aff3 t 1 0 0 r + aff3 t 0 1 0 r +
    t * aff3 t 2 0 (1 / 2) r + (1 - t) * aff3 t 2 1 (1 / 2) r
private theorem normalizedCost_eq_positiveCostPieces {t r : ℝ} (ht : t ≤ 1) (hr : r ∈ Ioo 0 1) :
    normalizedCost t r = positiveCostPieces t r := by
  have hb : 0 < 1 - t * r := sub_pos.mpr ((mul_le_of_le_one_left hr.1.le ht).trans_lt hr.2)
  have hS : 0 < Real.sqrt (1 - t * r) := Real.sqrt_pos.2 hb
  have e2 : Real.exp (-(2 * Real.log r)) = (r^2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hr.1]
  have eS : Real.exp (-((1 / 2) * Real.log (1 - t * r))) = (Real.sqrt (1 - t * r))⁻¹ := by
    rw [Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hb, Real.sqrt_eq_rpow]
  unfold positiveCostPieces normalizedCost
  simp only [aff3_eval, zero_mul, neg_zero, Real.exp_zero, one_mul, mul_one, e2, eS,
    Real.exp_neg, Real.exp_log hr.1, Real.exp_log (sub_pos.mpr hr.2)]
  let s := Real.sqrt (1 - t * r)
  change (1 + s) / (r^2 * (1 - r)) - t / (4 * r) = (r^2)⁻¹ + (1 - t / 4) * r⁻¹ + (1 - r)⁻¹ +
    t * ((r^2)⁻¹ * s⁻¹) + (1 - t) * ((r^2)⁻¹ * (1 - r)⁻¹ * s⁻¹)
  have hsq : s^2 = 1 - t * r := Real.sq_sqrt hb.le
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne', hS.ne']
  have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
  linear_combination 4 * s⁻¹ * hsq - 4 * s * hinv
private theorem normalizedCost_smooth_fourth_pos {t r : ℝ}
    (ht : t ∈ Ioc 0 1) (hr : r ∈ Ioo 0 1) :
    ContDiffAt ℝ 4 (normalizedCost t) r ∧ 0 < iteratedDeriv 4 (normalizedCost t) r := by
  have p0 := aff3_properties ht.2 (a := 2) (b := 0) (c := 0) (by norm_num) le_rfl le_rfl hr
  have p1 := aff3_properties ht.2 (a := 1) (b := 0) (c := 0) (by norm_num) le_rfl le_rfl hr
  have p2 := aff3_properties ht.2 (a := 0) (b := 1) (c := 0) le_rfl (by norm_num) le_rfl hr
  have p3 := aff3_properties ht.2 (a := 2) (b := 0) (c := 1 / 2) (by norm_num) le_rfl (by norm_num) hr
  have p4 := aff3_properties ht.2 (a := 2) (b := 1) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hr
  have s1 : ContDiffAt ℝ 4 (fun x => (1 - t / 4) * aff3 t 1 0 0 x) r := contDiffAt_const.mul p1.1
  have s3 : ContDiffAt ℝ 4 (fun x => t * aff3 t 2 0 (1 / 2) x) r := contDiffAt_const.mul p3.1
  have s4 : ContDiffAt ℝ 4 (fun x => (1 - t) * aff3 t 2 1 (1 / 2) x) r := contDiffAt_const.mul p4.1
  have hs := (((p0.1.add s1).add p2.1).add s3).add s4
  have he : normalizedCost t =ᶠ[𝓝 r] positiveCostPieces t :=
    (show EqOn (normalizedCost t) (positiveCostPieces t) (Ioo 0 1)
      from fun _ hx => normalizedCost_eq_positiveCostPieces ht.2 hx).eventuallyEq_of_mem
      (Ioo_mem_nhds hr.1 hr.2)
  have hs' : ContDiffAt ℝ 4 (positiveCostPieces t) r := hs
  refine ⟨hs'.congr_of_eventuallyEq he, ?_⟩
  rw [(he.iteratedDeriv 4).eq_of_nhds]
  unfold positiveCostPieces
  rw [iteratedDeriv_fun_add (((p0.1.add s1).add p2.1).add s3) s4,
    iteratedDeriv_fun_add ((p0.1.add s1).add p2.1) s3, iteratedDeriv_fun_add (p0.1.add s1) p2.1,
    iteratedDeriv_fun_add p0.1 s1, iteratedDeriv_const_mul _ p1.1,
    iteratedDeriv_const_mul _ p3.1, iteratedDeriv_const_mul _ p4.1]
  have hp0 := p0.2.2 (by norm_num)
  have hn1 := mul_nonneg (show 0 ≤ 1 - t / 4 by linarith [ht.2]) p1.2.1
  have hn3 := mul_nonneg ht.1.le p3.2.1
  have hn4 := mul_nonneg (sub_nonneg.mpr ht.2) p4.2.1
  linarith only [hp0, hn1, p2.2.1, hn3, hn4]
private theorem normalizedCost_second_strictConvex {t : ℝ} (ht : t ∈ Ioc 0 1) :
    StrictConvexOn ℝ (Ioo 0 1) (iteratedDeriv 2 (normalizedCost t)) := by
  have hDiff (x : ℝ) (hx : x ∈ Ioo 0 1) : ContDiffAt ℝ 4 (normalizedCost t) x :=
    (normalizedCost_smooth_fourth_pos ht hx).1
  have hs : ContDiffOn ℝ 4 (normalizedCost t) (Ioo 0 1) :=
    fun x hx => (hDiff x hx).contDiffWithinAt
  have hu : UniqueDiffOn ℝ (Ioo (0 : ℝ) 1) := isOpen_Ioo.uniqueDiffOn
  have hc := hs.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact hc.congr (fun x hx => (iteratedDerivWithin_eq_iteratedDeriv hu
      ((hDiff x hx).of_le (by norm_num)) hx).symm)
  · intro x hx
    rw [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
    exact (normalizedCost_smooth_fourth_pos ht hx).2
private theorem scaleGap_strictConvex {t a : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 1) (hm : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    StrictConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient (normalizedCost t) a) := by
  have hstat := (hm.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hc := normalizedCost_second_strictConvex ht
  exact (weightedIntegral_strictConvex ha hc (hc.convexOn.continuousOn isOpen_Ioo)).congr
    (fun x hx => (quadraticGapQuotient_eq_integral ha hx
      (fun z hz => (normalizedCost_smooth_fourth_pos ht hz).1.of_le (by norm_num)) hstat).symm)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (three_design_uniform_quadratic_gap)

/-- At every positive scale the extended quadratic cost - gap quotient has a unique minimizer. -/
theorem scale_gap_quotient_unique {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let profile := normalizedCost t
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      let Q := quadraticGapQuotient profile a
      StrictConvexOn ℝ (Ioo 0 1) Q ∧ (∃! b, b ∈ Ioo (0 : ℝ) 1 ∧ IsMinOn Q (Ioo 0 1) b) := by
  obtain ⟨a,ha,hu,_⟩ := three_design_uniform_quadratic_gap ht
  have ha0 : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1],ha.2⟩
  have hm := normalize_minimizer ht ha0 ((hu (a, 1)).mpr rfl).2
  exact ⟨a,ha,hu,scaleGap_strictConvex ht ha0 hm,scaleGap_exists_unique ha0 (scaleGap_strictConvex ht ha0 hm)
    (fun _ hx => scaleCost_reciprocal_lower ht.2 hx)⟩
private theorem aff3_third_at_two_thirds {t a b c : ℝ} (ht : t ≤ 1) :
    let d := t / (1 - t * (2 / 3))
    let m (n : ℕ) := a * (3 / 2 : ℝ)^n + b * (-3 : ℝ)^n + c * (-d)^n
    iteratedDeriv 3 (aff3 t a b c) (2/3) =
      -(aff3 t a b c (2/3) * (m 1 ^ 3 + 3 * (m 1 * m 2) + 2 * m 3)) := by
  have h := affinePowerProduct_third_eq Finset.univ ![a,b,c] ![(0 : ℝ),1,1]
    ![(1 : ℝ),-1,-t] (fun x hx i _ => aff3_base_pos ht hx i) (r := 2/3) (by norm_num)
  change iteratedDeriv 3 (aff3 t a b c) _ = _ at h
  dsimp only
  rw [h]
  simp [aff3, affineMoment, Fin.sum_univ_three, neg_div]
  ring_nf
  simp

private theorem normalizedCost_third_at_two_thirds {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let s := Real.sqrt (1 - t * (2/3))
    iteratedDeriv 3 (normalizedCost t) (2/3) =
      729 * (s+1) * (s^4*(175*s-75-4*s^2) + 6*s^2*(1-s) + 3*s-3) / (256*s^5) := by
  let r : ℝ := 2/3
  let s := Real.sqrt (1 - t * r)
  have hr : r ∈ Ioo 0 1 := by norm_num [r]
  have hb : 0 < 1-t*r := sub_pos.mpr ((mul_le_of_le_one_left hr.1.le ht.2).trans_lt hr.2)
  have hs : 0 < s := Real.sqrt_pos.2 hb
  have hsq : s^2 = 1-t*r := Real.sq_sqrt hb.le
  have smooth (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      ContDiffAt ℝ 3 (aff3 t a b c) r := (aff3_properties ht.2 ha hb hc hr).1.of_le (by norm_num)
  have p0 := smooth 2 0 0 (by norm_num) le_rfl le_rfl
  have p1 := smooth 1 0 0 (by norm_num) le_rfl le_rfl
  have p2 := smooth 0 1 0 le_rfl (by norm_num) le_rfl
  have p3 := smooth 2 0 (1/2) (by norm_num) le_rfl (by norm_num)
  have p4 := smooth 2 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  have s1 : ContDiffAt ℝ 3 (fun x => (1 - t / 4) * aff3 t 1 0 0 x) r := contDiffAt_const.mul p1
  have s3 : ContDiffAt ℝ 3 (fun x => t * aff3 t 2 0 (1 / 2) x) r := contDiffAt_const.mul p3
  have s4 : ContDiffAt ℝ 3 (fun x => (1 - t) * aff3 t 2 1 (1 / 2) x) r := contDiffAt_const.mul p4
  have he : normalizedCost t =ᶠ[𝓝 r] positiveCostPieces t :=
    (show EqOn (normalizedCost t) (positiveCostPieces t) (Ioo 0 1)
      from fun _ hx => normalizedCost_eq_positiveCostPieces ht.2 hx).eventuallyEq_of_mem
      (Ioo_mem_nhds hr.1 hr.2)
  have e2 : Real.exp (-(2 * Real.log r)) = (r^2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hr.1]
  have eS : Real.exp (-((1 / 2) * Real.log (1 - t * r))) = s⁻¹ := by
    dsimp only [s]
    rw [Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hb, Real.sqrt_eq_rpow]
  change iteratedDeriv 3 (normalizedCost t) r = _
  rw [(he.iteratedDeriv 3).eq_of_nhds]
  unfold positiveCostPieces
  rw [iteratedDeriv_fun_add (((p0.add s1).add p2).add s3) s4,
    iteratedDeriv_fun_add ((p0.add s1).add p2) s3, iteratedDeriv_fun_add (p0.add s1) p2,
    iteratedDeriv_fun_add p0 s1, iteratedDeriv_const_mul _ p1,
    iteratedDeriv_const_mul _ p3, iteratedDeriv_const_mul _ p4]
  simp only [show r = (2/3:ℝ) by rfl, aff3_third_at_two_thirds ht.2]
  have htemp : t = 3/2 * (1-s^2) := by dsimp [r] at hsq; linarith
  change _ = 729 * (s+1) * (s^4*(175*s-75-4*s^2) + 6*s^2*(1-s) + 3*s-3) / (256*s^5)
  simp only [aff3_eval, ← show r = (2/3:ℝ) by rfl, e2, eS, zero_mul, neg_zero,
    Real.exp_zero, mul_one, one_mul]
  rw [show 1-t*r = s^2 from hsq.symm, htemp]
  norm_num [r, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1/3),
    Real.exp_log (by norm_num : (0 : ℝ) < 2/3)]
  field_simp [hs.ne']
  ring

private theorem normalizedCost_third_pos_at_two_thirds {t : ℝ} (ht : t ∈ Ioc 0 1) :
    0 < iteratedDeriv 3 (normalizedCost t) (2/3) := by
  rw [normalizedCost_third_at_two_thirds ht]
  let s := Real.sqrt (1 - t * (2/3))
  have harg : 0 ≤ 1-t*(2/3) := by linarith [ht.2]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1-t*(2/3) := Real.sq_sqrt harg
  have hl : (4/7 : ℝ) ≤ s := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < s+4/7 by positivity), ht.2]
  have hu : s ≤ 1 := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < s+1 by positivity), ht.1]
  have hsq : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ s+1 by positivity)]
  have hf : 21 ≤ 175*s-75-4*s^2 := by linarith
  have hp : (4/7 : ℝ)^4 ≤ s^4 := pow_le_pow_left₀ (by norm_num) hl 4
  have hm : (4/7 : ℝ)^4 * 21 ≤ s^4*(175*s-75-4*s^2) :=
    mul_le_mul hp hf (by norm_num) (by positivity)
  have hn : 0 ≤ 6*s^2*(1-s) := mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have hpoly : 0 < s^4*(175*s-75-4*s^2) + 6*s^2*(1-s) + 3*s-3 := by linarith
  change 0 < 729 * (s+1) * _ / (256*s^5)
  have hs' : 0 < s := by linarith
  positivity

private theorem normalizedCost_second_strictMono_from_two_thirds {t : ℝ} (ht : t ∈ Ioc 0 1) :
    StrictMonoOn (iteratedDeriv 2 (normalizedCost t)) (Ico (2/3 : ℝ) 1) := by
  have hs (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 4 (normalizedCost t) x :=
    (normalizedCost_smooth_fourth_pos ht hx).1
  have hc3 : ContinuousOn (iteratedDeriv 3 (normalizedCost t)) (Ioo 0 1) := by
    have hd : ContDiffOn ℝ 4 (normalizedCost t) (Ioo 0 1) :=
      fun x hx => (hs x hx).contDiffWithinAt
    have hu : UniqueDiffOn ℝ (Ioo (0 : ℝ) 1) := isOpen_Ioo.uniqueDiffOn
    exact (hd.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) hu).congr
      (fun x hx => (iteratedDerivWithin_eq_iteratedDeriv hu
        ((hs x hx).of_le (by norm_num)) hx).symm)
  have hm : StrictMonoOn (iteratedDeriv 3 (normalizedCost t)) (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo ..) hc3 ?_
    intro x hx
    rw [interior_Ioo] at hx
    rw [← iteratedDeriv_succ]
    exact (normalizedCost_smooth_fourth_pos ht hx).2
  have hi : Ico (2/3 : ℝ) 1 ⊆ Ioo 0 1 := fun x hx =>
    ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico ..)
    (((normalizedCost_second_strictConvex ht).convexOn.continuousOn isOpen_Ioo).mono hi) ?_
  intro x hx
  rw [← iteratedDeriv_succ]
  exact (normalizedCost_third_pos_at_two_thirds ht).trans_le
    (hm.monotoneOn (by norm_num) (hi (interior_subset hx)) (interior_subset hx).1)

private theorem scaleGap_strictMono_from_two_thirds {t a : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ico (2/3 : ℝ) 1) (hmin : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    StrictMonoOn (quadraticGapQuotient (normalizedCost t) a) (Ico (2/3 : ℝ) 1) := by
  have hi : Ico (2/3 : ℝ) 1 ⊆ Ioo 0 1 := fun x hx =>
    ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds (hi ha))).deriv_eq_zero
  let g := iteratedDeriv 2 (normalizedCost t)
  have hg : StrictMonoOn g (Ico (2/3 : ℝ) 1) := normalizedCost_second_strictMono_from_two_thirds ht
  let f (r s : ℝ) := (1-s) * g ((1-s)*a+s*r)
  have harg {r s : ℝ} (hr : r ∈ Ico (2/3 : ℝ) 1) (hs : s ∈ Icc 0 1) :
      (1-s)*a+s*r ∈ Ico (2/3 : ℝ) 1 :=
    (convex_Ico ..) ha hr (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hf {r : ℝ} (hr : r ∈ Ico (2/3 : ℝ) 1) : ContinuousOn (f r) (Icc 0 1) := by
    unfold f
    apply ContinuousOn.mul
    · fun_prop
    exact ((normalizedCost_second_strictConvex ht).convexOn.continuousOn isOpen_Ioo).comp
      (by fun_prop) (fun _ hs => hi (harg hr hs))
  intro x hx y hy hxy
  rw [quadraticGapQuotient_eq_integral (hi ha) (hi hx)
    (fun z hz => (normalizedCost_smooth_fourth_pos ht hz).1.of_le (by norm_num)) hstat,
    quadraticGapQuotient_eq_integral (hi ha) (hi hy)
    (fun z hz => (normalizedCost_smooth_fourth_pos ht hz).1.of_le (by norm_num)) hstat]
  change (∫ s in (0:ℝ)..1, f x s) < ∫ s in (0:ℝ)..1, f y s
  have hcmp {s : ℝ} (hs : s ∈ Icc 0 1) (hs0 : 0 < s) :
      g ((1-s)*a+s*x) < g ((1-s)*a+s*y) :=
    hg (harg hx hs) (harg hy hs) (add_lt_add_right (mul_lt_mul_of_pos_left hxy hs0) _)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one (hf hx) (hf hy)
  · intro s hs
    exact mul_le_mul_of_nonneg_left (hcmp (Ioc_subset_Icc_self hs) hs.1).le (sub_nonneg.mpr hs.2)
  · refine ⟨1/2, by norm_num, ?_⟩
    exact mul_lt_mul_of_pos_left (hcmp (by norm_num) (by norm_num)) (by norm_num)

/-- The extended gap quotient is strictly increasing from two thirds, to the left of the cost optimum. -/
theorem scale_gap_quotient_minimizer_left {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let profile := normalizedCost t
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2/3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a,1)) ∧
      let Q := quadraticGapQuotient profile a
      StrictMonoOn Q (Ico (2/3 : ℝ) 1) ∧ (∃ b ∈ Ioo (0 : ℝ) 1, IsMinOn Q (Ioo 0 1) b) ∧
      ∀ b ∈ Ioo (0 : ℝ) 1, IsMinOn Q (Ioo 0 1) b → b < a := by
  obtain ⟨a, ha, hu, _, hex⟩ := scale_gap_quotient_unique ht
  have ha0 : a ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha.1, ha.2⟩
  have hm := normalize_minimizer ht ha0 ((hu (a,1)).mpr rfl).2
  have ham : a ∈ Ico (2/3 : ℝ) 1 := ⟨ha.1.le, ha.2⟩
  have hg := scaleGap_strictMono_from_two_thirds ht ham hm
  refine ⟨a, ha, hu, hg, hex.exists, ?_⟩
  intro b hb hmin
  by_contra! hab
  have hb' : b ∈ Ico (2/3 : ℝ) 1 := ⟨ha.1.le.trans hab,hb.2⟩
  have hc : (2/3 : ℝ) ∈ Ico (2/3 : ℝ) 1 := by norm_num
  have hc' : (2/3 : ℝ) ∈ Ioo 0 1 := by norm_num
  exact ((hg hc hb' (ha.1.trans_le hab)).not_ge (hmin hc'))

open Filter
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost_strictConvex)


private def al : ℝ := 54341393 / 100000000
private def ah : ℝ := 54341394 / 100000000

private theorem test_optimum_bracket {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a) :
    1 - ah^2 < a ∧ a < 1 - al^2 := by
  let left := 1 - ah^2
  let right := 1 - al^2
  have hleft : left ∈ Ioo (0 : ℝ) 1 := by norm_num [left, ah]
  have hright : right ∈ Ioo (0 : ℝ) 1 := by norm_num [right, al]
  have hlow : deriv (normalizedCost 1) left < 0 := by
    rw [(hasDerivAt_F hleft).deriv]
    unfold endpointFirstDerivative
    rw [show 1 - left = ah^2 by simp [left], Real.sqrt_sq (show 0 ≤ ah by norm_num [ah])]
    norm_num [left, ah]
  have hhigh : 0 < deriv (normalizedCost 1) right := by
    rw [(hasDerivAt_F hright).deriv]
    unfold endpointFirstDerivative
    rw [show 1 - right = al^2 by simp [right], Real.sqrt_sq (show 0 ≤ al by norm_num [al])]
    norm_num [right, al]
  have hstat := (hm.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hmono := ((D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.normalizedCost_strictConvex
    (t := 1) (by norm_num)).strictMonoOn_deriv (fun _ hx => (hasDerivAt_F hx).differentiableAt)).monotoneOn
  refine ⟨?_, ?_⟩
  · by_contra! h
    linarith [hmono ha hleft h]
  · by_contra! h
    linarith [hmono hright ha h]

private theorem optimum_value_bracket {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a) :
    (101699638 : ℝ) / 10000000 ≤ normalizedCost 1 a ∧
      normalizedCost 1 a ≤ (101699647 : ℝ) / 10000000 := by
  have hap : 0 < a := ha.1
  let s := Real.sqrt (1 - a)
  let rlo := 1 - ah^2
  let rhi := 1 - al^2
  obtain ⟨hr0, hr1⟩ := test_optimum_bracket ha hm
  have hr0' : rlo ≤ a := hr0.le
  have hr1' : a ≤ rhi := hr1.le
  have hal : 0 < al := by norm_num [al]
  have hah : 0 < ah := by norm_num [ah]
  have hrlo : 0 < rlo := by norm_num [rlo, ah]
  have hsq : s^2 = 1 - a := Real.sq_sqrt (by linarith [ha.2])
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith [ha.2])
  have hl : al ≤ s := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith) h]
  have hu : s ≤ ah := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith) h]
  have hfracLo : (1 + al) / (rhi^2 * ah^2) ≤ (1 + s) / (a^2 * s^2) := by
    gcongr
  have hfracHi : (1 + s) / (a^2 * s^2) ≤ (1 + ah) / (rlo^2 * al^2) := by
    gcongr
  have hsubLo : 1 / (4 * rhi) ≤ 1 / (4 * a) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hsubHi : 1 / (4 * a) ≤ 1 / (4 * rlo) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold normalizedCost
  simp only [one_mul]
  change _ ≤ (1 + s) / (a^2 * (1 - a)) - 1 / (4 * a) ∧ (1 + s) / (a^2 * (1 - a)) - 1 / (4 * a) ≤ _
  rw [← hsq]
  constructor
  · exact (show (101699638 : ℝ) / 10000000 ≤ (1 + al) / (rhi^2 * ah^2) - 1 / (4 * rlo) by
      norm_num [al, ah, rlo, rhi]).trans (sub_le_sub hfracLo hsubHi)
  · exact (sub_le_sub hfracHi hsubLo).trans
      (show (1 + ah) / (rlo^2 * al^2) - 1 / (4 * rhi) ≤ (101699647 : ℝ) / 10000000 by
        norm_num [al, ah, rlo, rhi])

private theorem offDiagonalDeriv {a r : ℝ} (hr : r ∈ Ioo 0 1) (hne : r ≠ a) :
    HasDerivAt (quadraticGapQuotient (normalizedCost 1) a)
      (((endpointFirstDerivative r + 128 * r) * (r - a) - 2 * (normalizedCost 1 r - normalizedCost 1 a))/
        (r - a)^3) r := by
  have hn : r - a ≠ 0 := sub_ne_zero.mpr hne
  have h1 := (hasDerivAt_F hr).sub_const (normalizedCost 1 a)
  have h2 := ((hasDerivAt_id r).sub_const a).pow 2
  have hh := HasDerivAt.fun_div h1 h2 (by change (r - a)^2 ≠ 0; exact pow_ne_zero 2 hn)
  have he : quadraticGapQuotient (normalizedCost 1) a =ᶠ[𝓝 r]
      (fun x => (normalizedCost 1 x - normalizedCost 1 a) / (x - a)^2) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with x hx
    simp [quadraticGapQuotient, hx]
  convert hh.congr_of_eventuallyEq he using 1
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hn]

private def bl : ℝ := 64051 / 100000
private def bh : ℝ := 64052 / 100000

private theorem test_gap_optimum_bracket {a b : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1)
    (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hmin : IsMinOn (quadraticGapQuotient (normalizedCost 1) a) (Ioo 0 1) b) :
    1 - bh^2 < b ∧ b < 1 - bl^2 := by
  let left := 1 - bh^2
  let right := 1 - bl^2
  have hl : left ∈ Ioo (0 : ℝ) 1 := by norm_num [left, bh]
  have hr : right ∈ Ioo (0 : ℝ) 1 := by norm_num [right, bl]
  obtain ⟨ha0, ha1⟩ := test_optimum_bracket ha hm
  obtain ⟨he0, he1⟩ := optimum_value_bracket ha hm
  have har : right < a := (show right < 1 - ah^2 by norm_num [right, bl, ah]).trans ha0
  have hal : left < a := (show left < right by norm_num [left, right, bh, bl]).trans har
  let Q := quadraticGapQuotient (normalizedCost 1) a
  have hdl := (offDiagonalDeriv hl hal.ne).deriv
  have hdr := (offDiagonalDeriv hr har.ne).deriv
  have hleft : deriv Q left < 0 := by
    change deriv (quadraticGapQuotient (normalizedCost 1) a) left < 0
    rw [hdl]
    have hneg : (left - a)^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hal.ne)) (sub_neg.mpr hal)
    apply div_neg_of_pos_of_neg _ hneg
    have hnorm : normalizedCost 1 left = (1 + bh) / (left^2 * bh^2) - 1 / (4 * left) := by
      unfold normalizedCost
      simp only [one_mul]
      rw [show 1 - left = bh^2 by simp [left], Real.sqrt_sq (show 0 ≤ bh by norm_num [bh])]
    rw [hnorm]
    unfold endpointFirstDerivative
    rw [show 1 - left = bh^2 by simp [left], Real.sqrt_sq (show 0 ≤ bh by norm_num [bh])]
    norm_num [left, bh, ah, al] at *
    linarith
  have hright : 0 < deriv Q right := by
    change 0 < deriv (quadraticGapQuotient (normalizedCost 1) a) right
    rw [hdr]
    have hneg : (right - a)^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr har.ne)) (sub_neg.mpr har)
    apply div_pos_of_neg_of_neg _ hneg
    have hnorm : normalizedCost 1 right = (1 + bl) / (right^2 * bl^2) - 1 / (4 * right) := by
      unfold normalizedCost
      simp only [one_mul]
      rw [show 1 - right = bl^2 by simp [right], Real.sqrt_sq (show 0 ≤ bl by norm_num [bl])]
    rw [hnorm]
    unfold endpointFirstDerivative
    rw [show 1 - right = bl^2 by simp [right], Real.sqrt_sq (show 0 ≤ bl by norm_num [bl])]
    norm_num [right, bl, ah, al] at *
    linarith
  have hconv := scaleGap_strictConvex (t := 1) (by norm_num) ha hm
  refine ⟨?_, ?_⟩
  · by_contra! h
    rcases h.lt_or_eq with hb' | hb'
    · have hsl := hconv.convexOn.slope_le_of_hasDerivAt hb hl hb'
        (offDiagonalDeriv hl hal.ne)
      rw [slope_def_field] at hsl
      rw [← hdl] at hsl
      exact hleft.not_ge ((div_nonneg (sub_nonneg.mpr (hmin hl)) (sub_pos.mpr hb').le).trans hsl)
    · have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
      rw [hb'] at hstat
      exact hleft.ne hstat
  · by_contra! h
    rcases h.lt_or_eq with hb' | hb'
    · have hsl := hconv.convexOn.le_slope_of_hasDerivAt hr hb hb'
        (offDiagonalDeriv hr har.ne)
      rw [slope_def_field] at hsl
      rw [← hdr] at hsl
      exact hright.not_ge (hsl.trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmin hr)) (sub_pos.mpr hb').le))
    · have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
      rw [← hb'] at hstat
      exact hright.ne' hstat

private theorem stationary_branch_matches
    {profile : ℝ → ℝ → ℝ} {a optimum : ℝ → ℝ}
    (hstrict : ∀ t ∈ Ioc (0 : ℝ) 1, StrictConvexOn ℝ (Ioo 0 1) (profile t))
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, optimum t ∈ Ioo 0 1 ∧
      IsMinOn (profile t) (Ioo 0 1) (optimum t))
    (hlocal : ∀ᶠ t in 𝓝 (1 : ℝ), a t ∈ Ioo 0 1 ∧ HasDerivAt (profile t) 0 (a t)) :
    a =ᶠ[𝓝[Iic 1] 1] optimum := by
  have hpos : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), 0 < t :=
    (show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from Ioi_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), t ≤ 1 := self_mem_nhdsWithin
  filter_upwards [hpos, hle, hlocal.filter_mono nhdsWithin_le_nhds] with t ht₀ ht₁ ht
  have hconv := hstrict t ⟨ht₀, ht₁⟩
  obtain ⟨hoptMem, hoptMin⟩ := hopt t ⟨ht₀, ht₁⟩
  have hmin : IsMinOn (profile t) (Ioo 0 1) (a t) := by
    apply hconv.convexOn.isMinOn_of_rightDeriv_eq_zero
    · simpa only [interior_Ioo] using ht.1
    · exact ht.2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  exact hconv.eq_of_isMinOn hmin hoptMin ht.1 hoptMem

private theorem scalar_map_invertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) :
    L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by
    calc
      L x = L (x • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = x * L 1 := by
        simpa only [smul_eq_mul] using L.map_smul x (1 : ℝ)
  let M := ContinuousLinearMap.toSpanSingleton ℝ (L 1)⁻¹
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := M)
  · apply ContinuousLinearMap.ext
    intro x
    change L (x * (L 1)⁻¹) = x
    rw [he]
    field_simp [h]
  · apply ContinuousLinearMap.ext
    intro x
    change L x * (L 1)⁻¹ = x
    rw [he]
    field_simp [h]

private noncomputable def secondProfile (a s : ℝ) : ℝ :=
  (1 + s) * (6 / a^4 + 2 / a^3 + 2 / s^6) -
    (-2 / a^3 - 1 / a^2 + 1 / s^4) / s -
    (1 / a^2 + 1 / a + 1 / s^2) / (4 * s^3) - 1 / (2 * a^3)

private theorem second_profile_at_gap_minimizer_lower {b s : ℝ}
    (hb0 : (58973 : ℝ) / 100000 ≤ b) (hb1 : b ≤ (58975 : ℝ) / 100000)
    (hs0 : (64051 : ℝ) / 100000 ≤ s) (hs1 : s ≤ (64052 : ℝ) / 100000) :
    138 < secondProfile b s := by
  let blo : ℝ := 58973 / 100000
  let bhi : ℝ := 58975 / 100000
  let slo : ℝ := 64051 / 100000
  let shi : ℝ := 64052 / 100000
  have hb0' : blo ≤ b := hb0
  have hb1' : b ≤ bhi := hb1
  have hs0' : slo ≤ s := hs0
  have hs1' : s ≤ shi := hs1
  have hbl : 0 < blo := by norm_num [blo]
  have hsl : 0 < slo := by norm_num [slo]
  have hb : 0 < b := hbl.trans_le hb0'
  have hs : 0 < s := hsl.trans_le hs0'
  have hmain : (1 + slo) * (6 / bhi^4 + 2 / bhi^3 + 2 / shi^6) ≤
      (1 + s) * (6 / b^4 + 2 / b^3 + 2 / s^6) := by
    gcongr
  have hb' : -2 / b^3 - 1 / b^2 + 1 / s^4 ≤ (-6 : ℝ) := by
    have hb₃ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (show 0 < b^3 by positivity) (show b^3 ≤ bhi^3 by gcongr)
    have hb₂ := one_div_le_one_div_of_le
      (show 0 < b^2 by positivity) (show b^2 ≤ bhi^2 by gcongr)
    have hss := one_div_le_one_div_of_le
      (show 0 < slo^4 by positivity) (show slo^4 ≤ s^4 by gcongr)
    norm_num [bhi, slo] at hb₃ hb₂ hss
    simp only [one_div, neg_div] at *
    linarith
  have hA : 1 / b^2 + 1 / b + 1 / s^2 ≤ (71 : ℝ) / 10 := by
    have hb₂ := one_div_le_one_div_of_le
      (show 0 < blo^2 by positivity) (show blo^2 ≤ b^2 by gcongr)
    have hb₁ := one_div_le_one_div_of_le hbl hb0'
    have hs₂ := one_div_le_one_div_of_le
      (show 0 < slo^2 by positivity) (show slo^2 ≤ s^2 by gcongr)
    norm_num [blo, slo] at hb₂ hb₁ hs₂
    simp only [one_div] at *
    linarith
  have hd : (-2 / b^3 - 1 / b^2 + 1 / s^4) / s ≤ (-6 : ℝ) / shi := by
    apply (div_le_div_of_nonneg_right hb' hs.le).trans
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) hs hs1')
  have hcurv : (1 / b^2 + 1 / b + 1 / s^2) / (4 * s^3) ≤ ((71 : ℝ) / 10) / (4 * slo^3) :=
    (div_le_div_of_nonneg_right hA (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr))
  have hlast : 1 / (2 * b^3) ≤ 1 / (2 * blo^3) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold secondProfile
  refine lt_of_lt_of_le ?_ (sub_le_sub (sub_le_sub (sub_le_sub hmain hd) hcurv) hlast)
  norm_num [blo, bhi, slo, shi]

private def costPair (p : ℝ × ℝ) : ℝ := normalizedCost p.1 p.2

private theorem costPair_smooth {p : ℝ × ℝ} (hr : p.2 ∈ Ioo 0 1)
    (hp : 0 < 1 - p.1 * p.2) : ContDiffAt ℝ 2 costPair p := by
  have hr₀ := hr.1.ne'
  have hr₁ := (sub_pos.mpr hr.2).ne'
  have hd := mul_ne_zero (pow_ne_zero 2 hr₀) hr₁
  have hd' := mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hr₀
  have hs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.sqrt (1 - q.1 * q.2)) p :=
    (Real.contDiffAt_sqrt hp.ne').comp p (by fun_prop)
  unfold costPair normalizedCost
  fun_prop

private theorem costRadial_smooth {p : ℝ × ℝ} (hr : p.2 ∈ Ioo 0 1)
    (hp : 0 < 1 - p.1 * p.2) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => deriv (normalizedCost q.1) q.2) p := by
  have hc := (costPair_smooth hr hp).fderiv_right (m := 1) (by norm_num)
  have he : (fun q : ℝ × ℝ => fderiv ℝ costPair q (0, 1)) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => deriv (normalizedCost q.1) q.2) := by
    have hr' : ∀ᶠ q in 𝓝 p, q.2 ∈ Ioo (0 : ℝ) 1 :=
      continuousAt_snd (isOpen_Ioo.mem_nhds hr)
    have hp' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < 1 - q.1 * q.2 :=
      (show ContinuousAt (fun q : ℝ × ℝ => 1 - q.1 * q.2) p by fun_prop) (Ioi_mem_nhds hp)
    filter_upwards [hr',hp'] with q hqr hqp
    rcases q with ⟨t, r⟩
    have hf := ((costPair_smooth (p := (t, r)) hqr hqp).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt (normalizedCost t)
        (fderiv ℝ costPair (t, r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
      hf.comp r (hasFDerivAt_prodMk_right t r)
    exact hcomp.hasDerivAt.deriv.symm
  exact (hc.clm_apply contDiffAt_const).congr_of_eventuallyEq he.symm

private theorem costRadial_at_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (deriv (normalizedCost 1)) (endpointSecondDerivative r + 128) r := by
  have he : (fun y => endpointFirstDerivative y + 128 * y) =ᶠ[𝓝 r] deriv (normalizedCost 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact (hasDerivAt_F hy).deriv.symm
  have h := (hasDerivAt_endpointFirstDerivative hr).fun_add ((hasDerivAt_id r).const_mul (128 : ℝ))
  simpa using h.congr_of_eventuallyEq he.symm

private theorem costCurvature_profile {r : ℝ} (hr : r ∈ Ioo 0 1) :
    endpointSecondDerivative r + 128 = secondProfile r (Real.sqrt (1 - r)) := by
  let s := Real.sqrt (1 - r)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hr.2)
  have hsq : s^2 = 1 - r := Real.sq_sqrt (sub_pos.mpr hr.2).le
  unfold endpointSecondDerivative secondProfile
  change 6 * r⁻¹^4 * ((1 - r)⁻¹ + s⁻¹) -
    4 * r⁻¹^3 * ((1 - r)⁻¹^2 + s⁻¹^3 / 2) +
    r⁻¹^2 * (2 * (1 - r)⁻¹^3 + 3 * s⁻¹^5 / 4) - r⁻¹^3 / 2 - 128 + 128 =
    (1 + s) * (6 / r^4 + 2 / r^3 + 2 / s^6) - (-2 / r^3 - 1 / r^2 + 1 / s^4) / s -
      (1 / r^2 + 1 / r + 1 / s^2) / (4 * s^3) - 1 / (2 * r^3)
  have he : r = 1 - s^2 := by linarith
  rw [← hsq]
  field_simp [hr.1.ne', hs.ne']
  rw [he]
  ring


private theorem implicit_branch_with_derivative
    {equation : ℝ × ℝ → ℝ} {x y d : ℝ}
    (hsmooth : ContDiffAt ℝ 1 equation (x, y)) (hz : equation (x, y) = 0)
    (hd : HasDerivAt (fun w => equation (x, w)) d y) (hd0 : d ≠ 0) :
    ∃ branch : ℝ → ℝ, branch x = y ∧ ContDiffAt ℝ 1 branch x ∧
      (∀ᶠ t in 𝓝 x, equation (t, branch t) = 0) ∧
      HasDerivAt branch (-deriv (fun t => equation (t, y)) x / d) x := by
  let L := fderiv ℝ equation (x, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let M := fderiv ℝ equation (x, y) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ
  have hf := (hsmooth.differentiableAt (by norm_num)).hasFDerivAt
  have hL : HasFDerivAt (fun w => equation (x, w)) L y :=
    hf.comp y (hasFDerivAt_prodMk_right x y)
  have hM : HasFDerivAt (fun t => equation (t, y)) M x :=
    hf.comp x (hasFDerivAt_prodMk_left x y)
  have hL1 : L 1 = d := by rw [← hL.hasDerivAt.deriv, hd.deriv]
  have hM1 : M 1 = deriv (fun t => equation (t, y)) x := hM.hasDerivAt.deriv.symm
  have hinv : L.IsInvertible := scalar_map_invertible (hL1 ▸ hd0)
  have hn : (1 : ℕ∞ω) ≠ 0 := by norm_num
  refine ⟨hsmooth.implicitFunction hn hinv, hsmooth.implicitFunction_apply_self hn hinv,
    hsmooth.contDiffAt_implicitFunction hn hinv, ?_, ?_⟩
  · simpa only [hz] using hsmooth.eventually_apply_implicitFunction hn hinv
  · have hh := (hsmooth.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt.hasDerivAt
    convert hh using 1
    change -deriv (fun t => equation (t, y)) x / d = -(L.inverse (M 1))
    rw [← hM1, neg_div]
    congr 1
    symm
    apply hinv.inverse_apply_eq.mpr
    calc
      M 1 = (M 1 / d) * d := (div_mul_cancel₀ _ hd0).symm
      _ = L ((M 1 / d) * 1) := by
        simpa only [smul_eq_mul, hL1] using (L.map_smul (M 1 / d) 1).symm
      _ = L (M 1 / d) := by rw [mul_one]

private theorem cost_differentiableAt {t r : ℝ} (hr : r ∈ Ioo 0 1)
    (hp : 0 < 1 - t * r) : DifferentiableAt ℝ (normalizedCost t) r := by
  have h := ((costPair_smooth (p := (t, r)) hr hp).differentiableAt (by norm_num)).hasFDerivAt
  have h' : HasFDerivAt (normalizedCost t)
      (fderiv ℝ costPair (t, r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
    h.comp r (hasFDerivAt_prodMk_right t r)
  exact h'.differentiableAt

private def gapStationaryEquation (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (normalizedCost p.1) p.2 * (p.2 - a p.1) -
    2 * (normalizedCost p.1 p.2 - normalizedCost p.1 (a p.1))

private theorem gapStationaryEquation_smooth {a : ℝ → ℝ} {b : ℝ}
    (ha : ContDiffAt ℝ 1 a 1) (ha1 : a 1 ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ContDiffAt ℝ 1 (gapStationaryEquation a) (1, b) := by
  have hb' : 0 < 1 - (1 : ℝ) * b := by simpa using sub_pos.mpr hb.2
  have ha' : 0 < 1 - (1 : ℝ) * a 1 := by simpa using sub_pos.mpr ha1.2
  have hd := costRadial_smooth (p := (1, b)) hb hb'
  have hcost : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => normalizedCost p.1 p.2) (1, b) :=
    (costPair_smooth (p := (1, b)) hb hb').of_le (by norm_num)
  have hp : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1, a p.1)) (1, b) :=
    contDiffAt_fst.prodMk (ha.comp (1, b) contDiffAt_fst)
  have hcostA : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => normalizedCost p.1 (a p.1)) (1, b) := by
    have h := (costPair_smooth (p := (1, a 1)) ha1 ha').of_le
      (show (1 : ℕ∞ω) ≤ 2 by norm_num)
    exact h.comp (1, b) hp
  unfold gapStationaryEquation
  fun_prop

private theorem hasDerivAt_gap_of_off_diagonal {t a r : ℝ} (hne : r ≠ a)
    (hf : DifferentiableAt ℝ (normalizedCost t) r) :
    HasDerivAt (quadraticGapQuotient (normalizedCost t) a)
      (gapStationaryEquation (fun _ => a) (t, r) / (r - a)^3) r := by
  have hn : r - a ≠ 0 := sub_ne_zero.mpr hne
  have hnum := hf.hasDerivAt.sub_const (normalizedCost t a)
  have hden := ((hasDerivAt_id r).sub_const a).pow 2
  have hd := HasDerivAt.fun_div hnum hden (by change (r - a)^2 ≠ 0; exact pow_ne_zero 2 hn)
  have he : quadraticGapQuotient (normalizedCost t) a =ᶠ[𝓝 r]
      (fun x => (normalizedCost t x - normalizedCost t a) / (x - a)^2) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with x hx
    simp [quadraticGapQuotient, hx]
  convert hd.congr_of_eventuallyEq he using 1
  simp only [gapStationaryEquation, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hn]


private theorem endpoint_curvature_at_gap_minimum {a b : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hn : IsMinOn (quadraticGapQuotient (normalizedCost 1) a) (Ioo 0 1) b) :
    138 < endpointSecondDerivative b + 128 := by
  obtain ⟨hlo, hhi⟩ := test_gap_optimum_bracket ha hb hm hn
  have hl : (58973 : ℝ) / 100000 ≤ b :=
    (show (58973 : ℝ) / 100000 ≤ 1 - bh^2 by norm_num [bh]).trans hlo.le
  have hu : b ≤ (58975 : ℝ) / 100000 :=
    hhi.le.trans (show 1 - bl^2 ≤ (58975 : ℝ) / 100000 by norm_num [bl])
  have hs : bl ≤ Real.sqrt (1 - b) := by
    rw [Real.le_sqrt (by norm_num [bl]) (sub_pos.mpr hb.2).le]
    linarith
  have hs' : Real.sqrt (1 - b) ≤ bh := by
    rw [Real.sqrt_le_left (by norm_num [bh])]
    linarith
  rw [costCurvature_profile hb]
  exact second_profile_at_gap_minimizer_lower hl hu hs hs'

private theorem gapStationaryEquation_radial {A : ℝ → ℝ} {a b : ℝ} (hA : A 1 = a)
    (hb : b ∈ Ioo 0 1) :
    HasDerivAt (fun r => gapStationaryEquation A (1, r))
      ((endpointSecondDerivative b + 128) * (b - a) - deriv (normalizedCost 1) b) b := by
  have hF := (hasDerivAt_F hb).differentiableAt.hasDerivAt
  have hD := costRadial_at_one hb
  have h := (hD.fun_mul ((hasDerivAt_id b).sub_const a)).fun_sub
    ((hF.sub_const (normalizedCost 1 a)).const_mul (2 : ℝ))
  simp only [gapStationaryEquation, hA]
  convert h using 1 <;> simp only [id, mul_one]
  ring

/-- Both optimizing inner ratios extend as C¹ functions through the unit scale. -/
theorem scale_optimizer_paths_at_one :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∃ A B : ℝ → ℝ,
        A 1 = a 1 ∧ B 1 = b 1 ∧ ContDiffAt ℝ 1 A 1 ∧ ContDiffAt ℝ 1 B 1 ∧
        A =ᶠ[𝓝[Iic 1] 1] a ∧ B =ᶠ[𝓝[Iic 1] 1] b ∧
        HasDerivAt A
          (-deriv (fun t => deriv (profile t) (a 1)) 1 /
            iteratedDeriv 2 (profile 1) (a 1)) 1 := by
  dsimp only
  intro a b hoptA hoptB
  have hunit : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨ha, ham⟩ := hoptA 1 hunit
  obtain ⟨hb, hbm⟩ := hoptB 1 hunit
  obtain ⟨a₀, ha₀, hu, hv, hconv, b₀, ⟨hb₀, hb₀m, hk₀⟩, _⟩ := endpoint_gap_quotient_unique
  have ha₀' : a₀ ∈ Ioo 0 1 := ⟨by linarith [ha₀.1],ha₀.2⟩
  have hb₀' : b₀ ∈ Ioo 0 1 := ⟨hb₀.1, hb₀.2.trans (by norm_num)⟩
  have ha₀m := normalize_minimizer hunit ha₀' ((hu (a₀, 1)).mpr rfl).2
  have heqa : a 1 = a₀ :=
    (normalizedCost_strictConvex hunit).eq_of_isMinOn ham ha₀m ha ha₀'
  have heqb : b 1 = b₀ := hconv.eq_of_isMinOn (heqa ▸ hbm) hb₀m hb hb₀'
  have hba : b 1 < a 1 := by rw [heqa, heqb]; exact hb₀.2.trans hv
  let k := quadraticGapQuotient (normalizedCost 1) (a 1) (b 1)
  have hk : k ∈ Ico (64 : ℝ) 69 := by simpa only [k, heqa, heqb] using hk₀
  have hkda : k ≤ iteratedDeriv 2 (normalizedCost 1) (a 1) / 2 := by
    have hle : k ≤ quadraticGapQuotient (normalizedCost 1) (a 1) (a 1) := hbm ha
    simpa [quadraticGapQuotient] using hle
  have hca : 0 < endpointSecondDerivative (a 1) + 128 := by
    rw [F_second_eq ha] at hkda
    linarith [hk.1]
  have hcb : 138 < endpointSecondDerivative (b 1) + 128 :=
    endpoint_curvature_at_gap_minimum ha hb ham hbm
  have haStat := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  obtain ⟨A, hA, hAs, hAz, hAd⟩ := implicit_branch_with_derivative
    (x := (1 : ℝ)) (y := a 1)
    (costRadial_smooth (p := (1, a 1)) ha (by simpa using sub_pos.mpr ha.2))
    haStat (costRadial_at_one ha) hca.ne'
  have hAm : ∀ᶠ t in 𝓝 (1 : ℝ), A t ∈ Ioo 0 1 := by
    apply hAs.continuousAt
    rw [hA]
    exact isOpen_Ioo.mem_nhds ha
  have hAp : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < 1 - t * A t := by
    have hcont : ContinuousAt (fun t : ℝ => 1 - t * A t) 1 := by
      have := hAs.continuousAt
      fun_prop
    apply hcont
    apply Ioi_mem_nhds
    simpa [hA] using sub_pos.mpr ha.2
  have hAe : A =ᶠ[𝓝[Iic 1] 1] a :=
    stationary_branch_matches (fun _ ht => normalizedCost_strictConvex ht) hoptA (by
      filter_upwards [hAm, hAp, hAz] with t ht htp hz
      exact ⟨ht, hz ▸ (cost_differentiableAt ht htp).hasDerivAt⟩)
  have hF1 := (hasDerivAt_F hb).differentiableAt
  have hQd := hasDerivAt_gap_of_off_diagonal hba.ne hF1
  have hQ0 := (hbm.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
  rw [hQd.deriv, div_eq_zero_iff] at hQ0
  have hgap0 : gapStationaryEquation A (1, b 1) = 0 := by
    have hq := hQ0.resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hba.ne))
    simpa only [gapStationaryEquation, hA] using hq
  have hprod : deriv (normalizedCost 1) (b 1) = 2 * k * (b 1 - a 1) := by
    have hn : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hba.ne
    unfold k quadraticGapQuotient
    rw [ite_eq_right hba.ne]
    field_simp [hn]
    unfold gapStationaryEquation at hgap0
    simp only [hA] at hgap0
    linear_combination hgap0
  have hnonzero :
      (endpointSecondDerivative (b 1) + 128) * (b 1 - a 1) - deriv (normalizedCost 1) (b 1) ≠ 0 := by
    rw [hprod, ← sub_mul]
    exact mul_ne_zero (sub_pos.mpr (show 2 * k < endpointSecondDerivative (b 1) + 128 by
      linarith [hk.2])).ne' (sub_ne_zero.mpr hba.ne)
  obtain ⟨B, hB, hBs, hBz, _⟩ := implicit_branch_with_derivative
    (gapStationaryEquation_smooth hAs (hA.symm ▸ ha) hb) hgap0
    (gapStationaryEquation_radial hA hb) hnonzero
  have hBm : ∀ᶠ t in 𝓝 (1 : ℝ), B t ∈ Ioo 0 1 := by
    apply hBs.continuousAt
    rw [hB]
    exact isOpen_Ioo.mem_nhds hb
  have hBA : ∀ᶠ t in 𝓝 (1 : ℝ), B t < A t :=
    hBs.continuousAt.eventually_lt hAs.continuousAt (by simpa only [hA, hB] using hba)
  have hpos : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), 0 < t :=
    (show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from Ioi_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), t ≤ 1 := self_mem_nhdsWithin
  have hBe : B =ᶠ[𝓝[Iic 1] 1] b := by
    filter_upwards [hAe, hpos, hle, hBA.filter_mono nhdsWithin_le_nhds,
      hBm.filter_mono nhdsWithin_le_nhds, hBz.filter_mono nhdsWithin_le_nhds]
      with t hta ht0 ht1 hlt hmem hzero
    have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have hs := scaleGap_strictConvex ht (hoptA t ht).1 (hoptA t ht).2
    have hf := cost_differentiableAt hmem
      (sub_pos.mpr ((mul_le_of_le_one_left hmem.1.le ht1).trans_lt hmem.2))
    have hd := hasDerivAt_gap_of_off_diagonal (show B t ≠ a t by rw [← hta]; exact hlt.ne) hf
    have hzero' : gapStationaryEquation (fun _ => a t) (t, B t) = 0 := by
      simpa only [gapStationaryEquation, ← hta] using hzero
    have hstat : HasDerivAt (quadraticGapQuotient (normalizedCost t) (a t)) 0 (B t) := by
      simpa only [hzero',zero_div] using hd
    have hmin : IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (B t) :=
      hs.convexOn.isMinOn_of_rightDeriv_eq_zero (by simpa only [interior_Ioo] using hmem)
        (hstat.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
    exact hs.eq_of_isMinOn hmin (hoptB t ht).2 hmem (hoptB t ht).1
  refine ⟨A, B, hA, hB, hAs, hBs, hAe, hBe, ?_⟩
  rwa [F_second_eq ha]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
