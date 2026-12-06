/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingRatioThreshold
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingRatioThreshold
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Deriv]
   utility: none
   digest: Compare the optimal anchored sampling ratio with an exact scale threshold. -/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness


/-! An exact threshold comparison for the optimal inner ratio of three anchored readings. -/

set_option autoImplicit false

open Set Real

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold

open AnchoredSamplingUniqueness (legalRatios normalize_minimizer normalizedCost
  normalizedCost_strictConvex)
open AnchoredOptimalSampling (optimal_three_anchored_ratios threeDesignCost)

private def coefficient (u : ℝ) : ℝ := u ^ 2 - 10 * u + 4

private noncomputable def smallRoot (u : ℝ) : ℝ :=
  let a := coefficient u
  4 * u / (a + sqrt (a ^ 2 - 8 * u ^ 3))

private def comparisonPolynomial (u s : ℝ) : ℝ := coefficient u * s - 2 * u - u ^ 2 * s ^ 2

private theorem comparison_sign {u s : ℝ} (hu : u ∈ Icc (2 / 7) (1 / 3)) (hs : s ∈ Icc 0 1) :
    (comparisonPolynomial u s < 0 ↔ s < smallRoot u) ∧
      (comparisonPolynomial u s = 0 ↔ s = smallRoot u) := by
  let a := coefficient u
  let D := a ^ 2 - 8 * u ^ 3
  let b := sqrt D
  let z := smallRoot u
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 := hu.2
  have ha : 2 / 3 ≤ a := by dsimp [a, coefficient]; nlinarith [sq_nonneg u]
  have hD : 0 ≤ D := by
    dsimp [D]
    have ha2 : (2 / 3 : ℝ) ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ha _
    have hu3 : u ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hu0.le hu1 _
    linarith
  have hb0 : 0 ≤ b := sqrt_nonneg D
  have hb2 : b ^ 2 = D := sq_sqrt hD
  have hab : 0 < a + b := by linarith
  have hz : z = 4 * u / (a + b) := rfl
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hb_lower : 4 * u - a ≤ b := by
    by_cases h : 4 * u - a ≤ 0
    · linarith
    · have hdiff : D - (4 * u - a) ^ 2 = 8 * u * (4 - 12 * u) := by
        dsimp [D, a, coefficient]
        ring
      have hmul : 0 ≤ 8 * u * (4 - 12 * u) := by
        exact mul_nonneg (by positivity) (by linarith)
      by_contra! hlt
      have hlt2 := pow_lt_pow_left₀ hlt hb0 (show 2 ≠ 0 by decide)
      nlinarith
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one hab]
    linarith
  have hroot : comparisonPolynomial u z = 0 := by
    rw [comparisonPolynomial, hz]
    change a * (4*u/(a+b)) - 2*u - u^2*(4*u/(a+b))^2 = 0
    field_simp [ne_of_gt hab]
    have hb2' : b ^ 2 = a ^ 2 - 8 * u ^ 3 := hb2
    linear_combination -2 * u * hb2'
  have hfactor : comparisonPolynomial u s = (s - z) * (a - u ^ 2 * (s + z)) := by
    rw [← sub_zero (comparisonPolynomial u s), ← hroot]
    dsimp [comparisonPolynomial, a]
    ring
  have hcoefficient : 0 < a - u ^ 2 * (s + z) := by
    have hu2 : u ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu1 _
    have hh : u ^ 2 * (s + z) ≤ (1/3 : ℝ)^2 * 2 := by
      exact mul_le_mul hu2 (by linarith [hs.2]) (add_nonneg hs.1 hz0) (by norm_num)
    linarith
  rw [hfactor]
  constructor
  · change (s-z) * (a-u^2*(s+z)) < 0 ↔ s < z
    rw [← zero_mul (a-u^2*(s+z)), mul_lt_mul_iff_of_pos_right hcoefficient, sub_neg]
  · change (s-z) * (a-u^2*(s+z)) = 0 ↔ s = z
    rw [mul_eq_zero, or_iff_left hcoefficient.ne', sub_eq_zero]

private theorem normalizedCost_hasDerivAt {t x : ℝ} (ht : t ≤ 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    let s := sqrt (1 - t * x)
    HasDerivAt (normalizedCost t)
      ((1+s)*comparisonPolynomial (1-x) s / (4*s*x^3*(1-x)^2)) x := by
  let s := sqrt (1 - t * x)
  have hradicand : 0 < 1 - t * x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht).trans_lt hx.2)
  have hs0 : 0 < s := sqrt_pos.2 hradicand
  have hs2 : s^2 = 1-t*x := sq_sqrt hradicand.le
  have hunit := sub_pos.mpr hx.2
  have hrad : HasDerivAt (fun y : ℝ => 1 - t * y) (-t) x := by
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - (fun y => t * y)) (-t) x
    simpa only [id_eq, mul_one, zero_sub] using
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul t)
  have hslope : HasDerivAt (fun y => sqrt (1-t*y)) (-t/(2*s)) x := by
    simpa only [Pi.sub_apply, div_eq_mul_inv, mul_comm] using hrad.sqrt hradicand.ne'
  have hp : HasDerivAt (fun y : ℝ => y^2*(1-y)) (x*(2-3*x)) x := by
    have hsub : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
      change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - id) (-1) x
      simpa using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    convert ((hasDerivAt_id x).pow 2).mul hsub using 1
    · rfl
    · norm_num [id_eq, Pi.pow_apply]
      ring
  have hq : HasDerivAt (fun y : ℝ => 4*y) 4 x := by
    simpa using (hasDerivAt_id x).const_mul (4:ℝ)
  have h := ((hslope.const_add (1:ℝ)).div hp (mul_pos (sq_pos_of_pos hx.1) hunit).ne').sub
    ((hasDerivAt_const x t).div hq (mul_pos (by norm_num) hx.1).ne')
  change HasDerivAt (normalizedCost t) _ x at h
  have hval :
      ((-t/(2*s) * (x^2*(1-x)) - (1+s) * (x*(2-3*x))) / (x^2*(1-x))^2 -
        ((0:ℝ)*(4*x) - t*4)/(4*x)^2) =
      ((1+s)*comparisonPolynomial (1-x) s / (4*s*x^3*(1-x)^2)) := by
    have hd : (4*s*x^3*(1-x)^2) ≠ 0 := (mul_pos (mul_pos (mul_pos (by norm_num) hs0) (pow_pos hx.1 3)) (sq_pos_of_pos hunit)).ne'
    apply (mul_right_cancel₀ hd)
    calc
      _ = -2*t*x*(1-x) + 4*s*(1+s)*(3*x-2) + t*s*x*(1-x)^2 := by
        field_simp [hs0.ne', hx.1.ne', hunit.ne']
        ring
      _ = (1+s)*comparisonPolynomial (1-x) s := by
        unfold comparisonPolynomial coefficient
        have htx : t*x-(1-s^2)=0 := by linarith only [hs2]
        linear_combination (s*(1-x)^2-2*(1-x)) * htx
      _ = _ := by field_simp [hd, hx.1.ne']
  convert h using 1
  exact hval.symm

/-- Scale where the normalized three-reading derivative vanishes at ratio r. -/
noncomputable def threshold (r : ℝ) : ℝ := (1 - smallRoot (1-r)^2)/r

private theorem derivative_sign {t r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hr : r ∈ Icc (2/3) (5/7)) :
    (deriv (normalizedCost t) r < 0 ↔ threshold r < t) ∧
      (deriv (normalizedCost t) r = 0 ↔ threshold r = t) := by
  let s := sqrt (1 - t*r)
  let u := 1-r
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hu : u ∈ Icc (2/7) (1/3) := ⟨by dsimp [u]; linarith [hr.2],
    by dsimp [u]; linarith [hr.1]⟩
  have hrad : 0 < 1-t*r := sub_pos.mpr ((mul_le_of_le_one_left hr'.1.le ht.2).trans_lt hr'.2)
  have hs0 : 0 < s := sqrt_pos.2 hrad
  have hs1 : s ≤ 1 := by
    simpa [s] using sqrt_le_sqrt (sub_le_self (1:ℝ) (mul_nonneg ht.1.le hr'.1.le))
  have hs2 : s^2 = 1-t*r := sq_sqrt hrad.le
  have hden : 0 < 4*s*r^3*(1-r)^2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hs0) (pow_pos hr'.1 _)) (sq_pos_of_pos (sub_pos.mpr hr'.2))
  have hn : 0 < 1+s := by linarith
  obtain ⟨hnegative, hequal⟩ := comparison_sign hu (show s ∈ Icc 0 1 from ⟨hs0.le, hs1⟩)
  have hz0 : 0 ≤ smallRoot u := by
    have hcoef : 0 < coefficient u := by
      unfold coefficient
      nlinarith [hu.2, sq_nonneg u]
    unfold smallRoot
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith [hu.1]))
      (add_nonneg hcoef.le (sqrt_nonneg _))
  have hsign : deriv (normalizedCost t) r < 0 ↔ s < smallRoot u := by
    rw [(normalizedCost_hasDerivAt ht.2 hr').deriv]
    change (1+s)*comparisonPolynomial u s / (4*s*r^3*(1-r)^2) < 0 ↔ s < smallRoot u
    rw [div_lt_iff₀ hden, zero_mul, ← mul_zero (1+s), mul_lt_mul_iff_of_pos_left hn]
    exact hnegative
  have hzero : deriv (normalizedCost t) r = 0 ↔ s = smallRoot u := by
    rw [(normalizedCost_hasDerivAt ht.2 hr').deriv]
    change (1+s)*comparisonPolynomial u s / (4*s*r^3*(1-r)^2) = 0 ↔ s = smallRoot u
    rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right hn.ne']
    exact hequal
  have hsq : s < smallRoot u ↔ s^2 < (smallRoot u)^2 := by
    constructor
    · intro h
      exact pow_lt_pow_left₀ h hs0.le (by decide)
    · intro h
      by_contra! hh'
      exact (not_lt_of_ge (pow_le_pow_left₀ hz0 hh' 2)) h
  constructor
  · rw [hsign, hsq, hs2, threshold, div_lt_iff₀ hr'.1]
    change 1-t*r < (smallRoot u)^2 ↔ 1-(smallRoot u)^2 < t*r
    constructor <;> intro h <;> linarith
  · have hsqeq : s = smallRoot u ↔ s^2 = (smallRoot u)^2 := by
      constructor
      · intro h
        rw [h]
      · intro h
        nlinarith [sq_nonneg (s-smallRoot u), mul_nonneg hs0.le hz0]
    rw [hzero, hsqeq, hs2, threshold, div_eq_iff hr'.1.ne']
    change 1-t*r = (smallRoot u)^2 ↔ 1-(smallRoot u)^2 = t*r
    constructor <;> intro h <;> linarith

private theorem optimal_localization {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (2/3 : ℝ) 1)
    (hcvx : StrictConvexOn ℝ (Ioo 0 1) (normalizedCost t))
    (hmin : IsMinOn (normalizedCost t) (Ioo 0 1) x) :
    x < 5/7 ∧ ∀ r ∈ Icc (2/3 : ℝ) (5/7),
      (r < x ↔ threshold r < t) ∧ (r = x ↔ threshold r = t) := by
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (normalizedCost t) u :=
    (normalizedCost_hasDerivAt ht.2 hu).differentiableAt
  have hd_mono := hcvx.strictMonoOn_deriv hd
  have hxzero := (hmin.isLocalMin (Ioo_mem_nhds hx'.1 hx'.2)).deriv_eq_zero
  have hr : (5/7 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hsquare : (1/2:ℝ)^2 < 1 - t * (5/7) := by nlinarith [ht.2]
  let s := sqrt (1 - t * (5/7))
  have hs0 : 0 < s := sqrt_pos.2 (by linarith [hsquare])
  have hs : (1/2:ℝ) < s := by
    have h := Real.sq_sqrt (show 0 ≤ 1-t*(5/7) by linarith [hsquare])
    change s^2 = 1-t*(5/7) at h
    by_contra! h'
    exact (not_lt_of_ge (pow_le_pow_left₀ hs0.le h' 2)) (by linarith [h, hsquare])
  have hs1 : s ≤ 1 := by
    simpa [s] using sqrt_le_sqrt (sub_le_self (1:ℝ) (mul_nonneg ht.1.le (show (0:ℝ) ≤ 5/7 by norm_num)))
  have hp : 0 < comparisonPolynomial (1 - 5/7) s := by
    have hmul : 0 ≤ (2/7:ℝ)^2 * s * (1-s) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hs1)
    unfold comparisonPolynomial coefficient
    nlinarith [hs, hmul]
  have hpositive : 0 < deriv (normalizedCost t) (5/7) := by
    rw [(normalizedCost_hasDerivAt ht.2 hr).deriv]
    change 0 < (1+s)*comparisonPolynomial (1-5/7) s / (4*s*(5/7)^3*(1-5/7)^2)
    exact div_pos (mul_pos (by linarith) hp)
      (mul_pos (mul_pos (mul_pos (by norm_num) hs0) (by norm_num)) (by norm_num))
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hh := hd_mono.monotoneOn hr hx' hle
    rw [hxzero] at hh
    exact (not_le_of_gt hpositive) hh
  · intro r hr
    obtain ⟨hsign, hequal⟩ := derivative_sign ht hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    constructor
    · rw [← hsign]
      constructor
      · intro hlt
        simpa only [hxzero] using hd_mono hr' hx' hlt
      · intro hneg
        by_contra! hle
        have hh := hd_mono.monotoneOn hx' hr' hle
        rw [hxzero] at hh
        exact (not_le_of_gt hneg) hh
    · rw [← hequal, ← hxzero]
      exact ⟨congrArg _, hd_mono.injOn hr' hx'⟩

/-- The optimal inner ratio is bracketed and compared with any test ratio by the same scale threshold. -/
theorem original_cost_threshold {t : ℝ} (ht : t ∈ Ioc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hmin : IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios z) :
    z.2 = 1 ∧ z.1 ∈ Ioo (2/3) (5/7) ∧
      ∀ r ∈ Icc (2/3 : ℝ) (5/7),
        let comparisonScale := threshold r
        (r < z.1 ↔ comparisonScale < t) ∧ (r = z.1 ↔ comparisonScale = t) := by
  obtain ⟨houter, hlower⟩ := (optimal_three_anchored_ratios ht).2 z hz hmin
  rcases z with ⟨x, y⟩
  change y = 1 at houter
  subst y
  change 2/3 < x at hlower
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1⟩
  have hnormalized := normalize_minimizer ht hx hmin
  obtain ⟨hupper, hcompare⟩ := optimal_localization ht ⟨hlower, hx.2⟩
    (normalizedCost_strictConvex ht) hnormalized
  exact ⟨rfl, ⟨hlower, hupper⟩, hcompare⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold
