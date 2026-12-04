/- GID: D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm
   generality: G
   mirror-B: D5/B/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lobachevsky multiplication and Bloch–Wigner angle identities by differential cancellation. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Interval
open Real

namespace EgorovVesnin

noncomputable def logSine (x : ℝ) : ℝ := Real.log (2 * Real.sin x)

noncomputable def lobachevsky (x : ℝ) : ℝ := -(∫ u in 0..x, logSine u)

example (x : ℝ) :
    lobachevsky x = -(∫ u in 0..x, Real.log |2 * Real.sin u|) := by
  simp only [lobachevsky, logSine, Real.log_abs]

private theorem ae_sin_shift_ne_zero (c : ℝ) : ∀ᵐ x : ℝ ∂volume, sin (x+c) ≠ 0 := by
  have h : ((fun n : ℤ => (n : ℝ) * π - c) '' (Set.univ : Set ℤ)).Countable :=
    Set.countable_univ.image _
  filter_upwards [h.ae_notMem (volume : Measure ℝ)] with x hx hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  exact hx ⟨n, Set.mem_univ _, by linarith⟩

private theorem sin_ne_zero_ae : ∀ᵐ x : ℝ ∂volume, Real.sin x ≠ 0 := by
  simpa only [add_zero] using ae_sin_shift_ne_zero 0

private theorem intervalIntegrable_logSine (a b : ℝ) :
    IntervalIntegrable logSine volume a b := by
  apply ((intervalIntegrable_const (c := log 2)).add
    (intervalIntegrable_log_sin : IntervalIntegrable (fun x => log (sin x)) volume a b)).congr_ae
  filter_upwards [ae_restrict_of_ae (s := Ι a b) sin_ne_zero_ae] with x hx
  exact (Real.log_mul (by norm_num) hx).symm

private theorem integral_logSine (a b : ℝ) :
    (∫ u in a..b, logSine u) =
      (b-a) * log 2 + ∫ u in a..b, log (sin u) := by
  calc
    _ = ∫ u in a..b, log 2 + log (sin u) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [sin_ne_zero_ae] with x hx _
      exact Real.log_mul (by norm_num) hx
    _ = _ := by
      have hs : IntervalIntegrable (fun x => log (sin x)) volume a b :=
        intervalIntegrable_log_sin
      rw [intervalIntegral.integral_add intervalIntegrable_const hs,
        intervalIntegral.integral_const, smul_eq_mul]

@[simp] theorem lobachevsky_zero : lobachevsky 0 = 0 := by simp [lobachevsky]

@[simp] theorem lobachevsky_pi_div_two : lobachevsky (π / 2) = 0 := by
  rw [lobachevsky, integral_logSine, integral_log_sin_zero_pi_div_two]
  ring

@[simp] theorem lobachevsky_pi : lobachevsky π = 0 := by
  rw [lobachevsky, integral_logSine, integral_log_sin_zero_pi]
  ring

private theorem lobachevsky_sub (a b : ℝ) :
    lobachevsky b - lobachevsky a = -(∫ u in a..b, logSine u) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_logSine 0 a) (intervalIntegrable_logSine a b)
  unfold lobachevsky
  linarith

@[simp] theorem lobachevsky_neg (x : ℝ) : lobachevsky (-x) = -lobachevsky x := by
  have h := intervalIntegral.integral_comp_neg (f := logSine) (a := 0) (b := x)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at h
  change (∫ y in 0..x, logSine (-y)) = -(∫ y in 0..-x, logSine y) at h
  have heven : (fun y => logSine (-y)) = logSine := by
    funext y
    simp [logSine, Real.sin_neg, mul_neg]
  rw [heven] at h
  unfold lobachevsky
  linarith

theorem lobachevsky_periodic : Function.Periodic lobachevsky π := by
  intro x
  have h := intervalIntegral.integral_comp_add_right (f := logSine) (a := 0) (b := x) π
  have hp : (fun y => logSine (y + π)) = logSine := by
    funext y
    simp [logSine, Real.sin_add_pi, mul_neg]
  rw [hp, zero_add] at h
  have hd := lobachevsky_sub π (x + π)
  rw [lobachevsky_pi, sub_zero, ← h] at hd
  exact hd

theorem continuous_lobachevsky : Continuous lobachevsky :=
  (intervalIntegral.continuous_primitive intervalIntegrable_logSine 0).neg

theorem lobachevsky_hasDerivAt {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt lobachevsky (-logSine x) x := by
  apply (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_logSine 0 x) _ _).neg
  · have hm : Measurable logSine :=
      Real.measurable_log.comp (measurable_const.mul Real.continuous_sin.measurable)
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  · have hsin : ContinuousAt (fun y : ℝ => 2 * sin y) x :=
      continuousAt_const.mul Real.continuous_sin.continuousAt
    exact (Real.continuousAt_log (x := 2 * sin x) (mul_ne_zero (by norm_num) hx)).comp_of_eq hsin rfl


private theorem intervalIntegrable_logSine_shift (a b c : ℝ) :
    IntervalIntegrable (fun x => logSine (x + c)) volume a b :=
  (IntervalIntegrable.comp_add_right_iff (f := logSine) (c := c)).mpr
    (intervalIntegrable_logSine (a + c) (b + c))

private theorem integral_logSine_shift (x c : ℝ) :
    (∫ u in 0..x, logSine (u + c)) = -(lobachevsky (x+c) - lobachevsky c) := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, lobachevsky_sub, neg_neg]

private theorem two_mul_integral_logSine (x : ℝ) :
    2 * (∫ u in 0..x, logSine (2*u)) = -lobachevsky (2*x) := by
  simpa only [smul_eq_mul, mul_zero, lobachevsky, neg_neg] using
    intervalIntegral.smul_integral_comp_mul_left logSine (a := 0) (b := x) 2

private theorem three_mul_integral_logSine (x : ℝ) :
    3 * (∫ u in 0..x, logSine (3*u)) = -lobachevsky (3*x) := by
  simpa only [smul_eq_mul, mul_zero, lobachevsky, neg_neg] using
    intervalIntegral.smul_integral_comp_mul_left logSine (a := 0) (b := x) 3

/-- The duplication law for the oriented Lobachevsky integral on the whole real line. -/
theorem lobachevsky_duplication (x : ℝ) :
    lobachevsky (2*x) = 2 * (lobachevsky x + lobachevsky (x+π/2)) := by
  have hprod (u : ℝ) : 2 * sin (2*u) = (2 * sin u) * (2 * sin (u+π/2)) := by
    rw [sin_two_mul, sin_add_pi_div_two]
    ring
  have h :
      (∫ u in 0..x, logSine (2*u)) =
        ∫ u in 0..x, logSine u + logSine (u+π/2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [sin_ne_zero_ae, ae_sin_shift_ne_zero (π/2)] with u hu hv _
    simp only [logSine, hprod u]
    exact log_mul (mul_ne_zero (by norm_num) hu) (mul_ne_zero (by norm_num) hv)
  rw [intervalIntegral.integral_add (intervalIntegrable_logSine 0 x)
    (intervalIntegrable_logSine_shift 0 x (π/2)), integral_logSine_shift,
    lobachevsky_pi_div_two, sub_zero] at h
  have hs := two_mul_integral_logSine x
  have hx : (∫ u in 0..x, logSine u) = -lobachevsky x := by simp [lobachevsky]
  rw [h, hx] at hs
  linarith

private theorem sin_triple_product (u : ℝ) :
    2 * sin (3*u) = ((2 * sin u) * (2 * sin (u+π/3))) * (2 * sin (u+2*π/3)) := by
  have harg : u + 2*π/3 = π + (u - π/3) := by ring
  rw [harg, add_comm π, sin_add_pi, sin_sub, sin_add u, sin_pi_div_three, cos_pi_div_three,
    Real.sin_three_mul]
  nlinarith [Real.sin_sq_add_cos_sq u, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    congrArg (fun v : ℝ => sin u * v) (Real.sin_sq_add_cos_sq u),
    congrArg (fun v : ℝ => sin u * cos u ^ 2 * v) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

/-- The triplication law for the oriented Lobachevsky integral on the whole real line. -/
theorem lobachevsky_triplication (x : ℝ) :
    lobachevsky (3*x) =
      3 * (lobachevsky x + lobachevsky (x+π/3) + lobachevsky (x+2*π/3)) := by
  have h :
      (∫ u in 0..x, logSine (3*u)) =
        ∫ u in 0..x, logSine u + logSine (u+π/3) + logSine (u+2*π/3) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [sin_ne_zero_ae, ae_sin_shift_ne_zero (π/3),
      ae_sin_shift_ne_zero (2*π/3)] with u hu hv hw _
    have h₂ : (2:ℝ) ≠ 0 := by norm_num
    simp only [logSine, sin_triple_product u]
    rw [log_mul (mul_ne_zero (mul_ne_zero h₂ hu) (mul_ne_zero h₂ hv)) (mul_ne_zero h₂ hw),
      log_mul (mul_ne_zero h₂ hu) (mul_ne_zero h₂ hv)]
  have hi := intervalIntegrable_logSine 0 x
  have hj := intervalIntegrable_logSine_shift 0 x (π/3)
  have hk := intervalIntegrable_logSine_shift 0 x (2*π/3)
  rw [intervalIntegral.integral_add (hi.add hj) hk, intervalIntegral.integral_add hi hj,
    integral_logSine_shift, integral_logSine_shift] at h
  have hs := three_mul_integral_logSine x
  have hx : (∫ u in 0..x, logSine u) = -lobachevsky x := by simp [lobachevsky]
  have hcancel : lobachevsky (2*π/3) = -lobachevsky (π/3) := by
    rw [show 2*π/3 = -(π/3) + π by ring, lobachevsky_periodic, lobachevsky_neg]
  rw [h, hx, hcancel] at hs
  linarith


/-- The Lobachevsky angle formula for the Bloch–Wigner function (Zagier, § I.3).
The total arguments give value zero at both 0 and 1. -/
noncomputable def blochWigner (z : ℂ) : ℝ :=
  lobachevsky z.arg + lobachevsky ((1-z).arg - z.arg) - lobachevsky (1-z).arg

@[simp] theorem blochWigner_zero : blochWigner 0 = 0 := by simp [blochWigner]

@[simp] theorem blochWigner_one : blochWigner 1 = 0 := by simp [blochWigner]

theorem blochWigner_one_sub (z : ℂ) : blochWigner (1-z) = -blochWigner z := by
  have h : (1 : ℂ) - (1-z) = z := by ring
  unfold blochWigner
  rw [h, show z.arg - (1-z).arg = -((1-z).arg - z.arg) by ring, lobachevsky_neg]
  ring

theorem complex_ne_zero_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact h rfl

private theorem hasDerivAt_arg_path {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (ht : (f t).im ≠ 0) :
    HasDerivAt (fun r => (f r).arg) (v / f t).im t := by
  have hg := hf.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inr ht))
  have h : HasDerivAt (fun r => Complex.imCLM (Complex.log (f r)))
      (Complex.imCLM (v / f t)) t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  simpa only [Complex.imCLM_apply, Complex.log_im] using h

private theorem sin_arg_sub_arg (z : ℂ) (hz : z.im ≠ 0) :
    sin ((1-z).arg - z.arg) = -z.im / (‖z‖ * ‖1-z‖) := by
  have hz₀ := complex_ne_zero_of_im_ne_zero hz
  have hw : (1-z).im ≠ 0 := by simpa using hz
  have hw₀ := complex_ne_zero_of_im_ne_zero hw
  rw [sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hz₀, Complex.cos_arg hw₀]
  simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.sub_re, Complex.one_re]
  field_simp [norm_ne_zero_iff.mpr hz₀, norm_ne_zero_iff.mpr hw₀]
  ring

private theorem logSine_div (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    log (2*(a/b)) = log (2*a) - log b := by
  rw [← mul_div_assoc, log_div (mul_ne_zero (by norm_num) ha) hb]

/-- The differential of the Bloch–Wigner angle formula along a real path,
at each nonreal value of the path. -/
theorem blochWigner_hasDerivAt {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (ht : (f t).im ≠ 0) :
    HasDerivAt (fun r => blochWigner (f r))
      (log ‖f t‖ * ((-v) / (1-f t)).im - log ‖1-f t‖ * (v / f t).im) t := by
  have hw : (1-f t).im ≠ 0 := by simpa using ht
  have hn : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr (complex_ne_zero_of_im_ne_zero ht)
  have hm : ‖1-f t‖ ≠ 0 := norm_ne_zero_iff.mpr (complex_ne_zero_of_im_ne_zero hw)
  have hpd := hasDerivAt_arg_path hf ht
  have hqd := hasDerivAt_arg_path (hf.const_sub 1) hw
  have hp : sin (f t).arg ≠ 0 := by
    rw [Complex.sin_arg]
    exact div_ne_zero ht hn
  have hq : sin (1-f t).arg ≠ 0 := by
    rw [Complex.sin_arg]
    exact div_ne_zero hw hm
  have hpq : sin ((1-f t).arg - (f t).arg) ≠ 0 := by
    rw [sin_arg_sub_arg _ ht]
    exact div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero hn hm)
  have hd := (((lobachevsky_hasDerivAt hp).comp t hpd).add
    ((lobachevsky_hasDerivAt hpq).comp t (hqd.sub hpd))).sub
    ((lobachevsky_hasDerivAt hq).comp t hqd)
  change HasDerivAt (fun r => blochWigner (f r)) _ t at hd
  convert hd using 1
  unfold logSine
  rw [sin_arg_sub_arg _ ht, logSine_div _ _ (neg_ne_zero.mpr ht) (mul_ne_zero hn hm),
    Complex.sin_arg, Complex.sin_arg, logSine_div _ _ ht hn, logSine_div _ _ hw hm,
    log_mul hn hm]
  simp only [Complex.sub_im, Complex.one_im, zero_sub]
  simp only [mul_neg, log_neg_eq_log]
  ring


private noncomputable def logarithmicData (z v : ℂ) : ℝ × ℝ :=
  (log ‖z‖, (v/z).im)

private noncomputable def alternating (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.2 - q.1 * p.2

private theorem logarithmicData_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (v u : ℂ) :
    logarithmicData (z*w) (v*w + z*u) = logarithmicData z v + logarithmicData w u := by
  have h : (v*w + z*u)/(z*w) = v/z + u/w := by
    field_simp
  apply Prod.ext
  · simp [logarithmicData, log_mul (norm_ne_zero_iff.mpr hz)
      (norm_ne_zero_iff.mpr hw)]
  · simp [logarithmicData, h, Complex.add_im]

private theorem logarithmicData_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (v u : ℂ) :
    logarithmicData (z/w) ((v*w - z*u)/w^2) = logarithmicData z v - logarithmicData w u := by
  have h : ((v*w - z*u)/w^2)/(z/w) = v/z - u/w := by
    field_simp
  apply Prod.ext
  · simp [logarithmicData, log_div (norm_ne_zero_iff.mpr hz)
      (norm_ne_zero_iff.mpr hw)]
  · simp [logarithmicData, h, Complex.sub_im]

private theorem alternating_five_term (p q u v h : ℝ × ℝ) :
    alternating p u + alternating q v - alternating (p+q) h -
      alternating (p+v-h) (u-h) - alternating (q+u-h) (v-h) = 0 := by
  simp only [alternating, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

noncomputable def fiveTermResidual (x y : ℂ) : ℝ :=
  blochWigner x + blochWigner y - blochWigner (x*y) -
    blochWigner (x*(1-y)/(1-x*y)) - blochWigner (y*(1-x)/(1-x*y))

/-- Along differentiable real paths the five-term residual is stationary
where all five Bloch–Wigner arguments are nonreal. -/
theorem fiveTermResidual_hasDerivAt
    {f g : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (hx : (f t).im ≠ 0) (hy : (g t).im ≠ 0) (hxy : (f t*g t).im ≠ 0)
    (hR : (f t*(1-g t)/(1-f t*g t)).im ≠ 0)
    (hS : (g t*(1-f t)/(1-f t*g t)).im ≠ 0) :
    HasDerivAt (fun r => fiveTermResidual (f r) (g r)) 0 t := by
  let x := f t
  let y := g t
  have hxn : x ≠ 0 := complex_ne_zero_of_im_ne_zero hx
  have hyn : y ≠ 0 := complex_ne_zero_of_im_ne_zero hy
  have hun : 1-x ≠ 0 := complex_ne_zero_of_im_ne_zero (by simpa [x] using hx)
  have hvn : 1-y ≠ 0 := complex_ne_zero_of_im_ne_zero (by simpa [y] using hy)
  have hhn : 1-x*y ≠ 0 := complex_ne_zero_of_im_ne_zero (by
    simpa only [x, y, Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero] using hxy)
  have hp := hf.mul hg
  have hR' := (hf.mul (hg.const_sub 1)).div (hp.const_sub 1) hhn
  have hS' := (hg.mul (hf.const_sub 1)).div (hp.const_sub 1) hhn
  have complement (z w : ℂ) (hn : 1-z*w ≠ 0) :
      1 - z*(1-w)/(1-z*w) = (1-z)/(1-z*w) := by
    field_simp
    ring
  have eRfun := complement x y hhn
  have eSfun : 1-y*(1-x)/(1-x*y) = (1-y)/(1-x*y) := by
    simpa only [mul_comm y x] using complement y x (by rwa [mul_comm y x])
  have complementVelocity (z w dz dw d : ℂ) (hd : d = dz*w+z*dw) :
      -(((dz*(1-w)+z*(-dw))*(1-z*w) - z*(1-w)*(-d))/(1-z*w)^2) =
        ((-dz)*(1-z*w) - (1-z)*(-d))/(1-z*w)^2 := by
    subst d
    ring
  have eRv := complementVelocity x y a b (a*y+x*b) rfl
  have eSv : -(((b*(1-x)+y*(-a))*(1-x*y) - y*(1-x)*(-(a*y+x*b)))/(1-x*y)^2) =
      ((-b)*(1-x*y) - (1-y)*(-(a*y+x*b)))/(1-x*y)^2 := by
    simpa only [mul_comm y x] using
      complementVelocity y x b a (a*y+x*b) (by ring)
  have hx' := blochWigner_hasDerivAt hf hx
  have hy' := blochWigner_hasDerivAt hg hy
  have hp' := blochWigner_hasDerivAt hp hxy
  have hr' := blochWigner_hasDerivAt hR' hR
  have hs' := blochWigner_hasDerivAt hS' hS
  have hd := ((((hx'.add hy').sub hp').sub hr').sub hs')
  change HasDerivAt (fun r => fiveTermResidual (f r) (g r)) _ t at hd
  convert hd using 1
  change 0 = alternating (logarithmicData x a) (logarithmicData (1-x) (-a)) +
    alternating (logarithmicData y b) (logarithmicData (1-y) (-b)) -
    alternating (logarithmicData (x*y) (a*y+x*b))
      (logarithmicData (1-x*y) (-(a*y+x*b))) -
    alternating (logarithmicData _ _) (logarithmicData _ _) -
    alternating (logarithmicData _ _) (logarithmicData _ _)
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [logarithmicData_mul hxn hyn, eRv, eSv, eRfun, eSfun]
  rw [logarithmicData_div (mul_ne_zero hxn hvn) hhn, logarithmicData_mul hxn hvn,
    logarithmicData_div hun hhn, logarithmicData_div (mul_ne_zero hyn hun) hhn,
    logarithmicData_mul hyn hun, logarithmicData_div hvn hhn]
  exact (alternating_five_term _ _ _ _ _).symm


theorem lobachevsky_periodic_two_pi : Function.Periodic lobachevsky (2*π) := by
  intro x
  rw [show x + 2*π = (x+π)+π by ring, lobachevsky_periodic, lobachevsky_periodic]

private noncomputable def angleLobachevsky : Real.Angle → ℝ :=
  lobachevsky_periodic_two_pi.lift

@[simp] private theorem angleLobachevsky_coe (a : ℝ) :
    angleLobachevsky (a : Real.Angle) = lobachevsky a := rfl

private theorem continuous_angleLobachevsky : Continuous angleLobachevsky :=
  continuous_coinduced_dom.mpr continuous_lobachevsky

theorem lobachevsky_sub_pi (x : ℝ) :
    lobachevsky (x-π) = lobachevsky x := by
  simpa only [sub_add_cancel] using (lobachevsky_periodic (x-π)).symm

private theorem lobachevsky_of_angle_eq {a b : ℝ} (h : (a : Real.Angle) = b) :
    lobachevsky a = lobachevsky b := congrArg angleLobachevsky h

theorem blochWigner_conj (z : ℂ) : blochWigner (star z) = -blochWigner z := by
  rw [blochWigner, blochWigner]
  have hc : 1-star z = star (1-z) := by simp
  rw [hc, lobachevsky_of_angle_eq (a := (star z).arg) (b := -z.arg) (by
        rw [Real.Angle.coe_neg]
        exact Complex.arg_conj_coe_angle z),
      lobachevsky_of_angle_eq (a := (star (1-z)).arg) (b := -((1-z).arg)) (by
        rw [Real.Angle.coe_neg]
        exact Complex.arg_conj_coe_angle (1-z)),
      lobachevsky_of_angle_eq (a := (star (1-z)).arg - (star z).arg)
        (b := -((1-z).arg-z.arg)) (by
          rw [Real.Angle.coe_neg, Real.Angle.coe_sub, Real.Angle.coe_sub]
          change ((Complex.arg (starRingEnd ℂ (1-z)) : Real.Angle) -
            (Complex.arg (starRingEnd ℂ z) : Real.Angle)) = _
          rw [Complex.arg_conj_coe_angle, Complex.arg_conj_coe_angle]
          abel)]
  simp only [lobachevsky_neg]
  ring

theorem blochWigner_ofReal (x : ℝ) : blochWigner (x : ℂ) = 0 := by
  have h := blochWigner_conj (x : ℂ)
  change blochWigner (starRingEnd ℂ (x : ℂ)) = _ at h
  rw [Complex.conj_ofReal] at h
  linarith

private theorem continuousAt_blochWigner_nonzero_one {z : ℂ} (hz : z ≠ 0) (ho : 1-z ≠ 0) :
    ContinuousAt blochWigner z := by
  have hp : ContinuousAt (fun w : ℂ => (w.arg : Real.Angle)) z :=
    Complex.continuousAt_arg_coe_angle hz
  have hq : ContinuousAt (fun w : ℂ => ((1-w).arg : Real.Angle)) z :=
    (Complex.continuousAt_arg_coe_angle ho).comp_of_eq
      (continuousAt_const.sub continuousAt_id) rfl
  have h : ContinuousAt (fun w : ℂ => angleLobachevsky (w.arg : Real.Angle) +
      angleLobachevsky (((1-w).arg : Real.Angle) - (w.arg : Real.Angle)) -
      angleLobachevsky ((1-w).arg : Real.Angle)) z :=
    ((continuous_angleLobachevsky.continuousAt.comp hp).add
      (continuous_angleLobachevsky.continuousAt.comp (hq.sub hp))).sub
      (continuous_angleLobachevsky.continuousAt.comp hq)
  unfold blochWigner
  simpa only [← Real.Angle.coe_sub, angleLobachevsky_coe] using h

private theorem continuousAt_blochWigner_zero : ContinuousAt blochWigner 0 := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hq : ContinuousAt (fun z : ℂ => (1-z).arg) 0 :=
    (Complex.continuousAt_arg (x := (1:ℂ)) (by simp [Complex.mem_slitPlane_iff])).comp_of_eq
      (continuousAt_const.sub continuousAt_id) (by simp)
  have hUC := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(2*π)) (b := 2*π)).uniformContinuousOn_of_continuous
      continuous_lobachevsky.continuousOn)
  obtain ⟨δ, hδ, hδgood⟩ := hUC (ε/2) (by positivity)
  obtain ⟨r, hr, hrgood⟩ := Metric.continuousAt_iff.mp hq (min δ π) (lt_min hδ pi_pos)
  refine ⟨r, hr, fun {z} hz => ?_⟩
  let p : ℝ := z.arg
  let q : ℝ := (1-z).arg
  have hqsmall : |q| < min δ π := by
    simpa [q, Real.dist_eq] using hrgood hz
  have hqδ := hqsmall.trans_le (min_le_left _ _)
  have hqπ := abs_lt.mp (hqsmall.trans_le (min_le_right _ _))
  have hp₁ : -π < p := Complex.neg_pi_lt_arg z
  have hp₂ : p ≤ π := Complex.arg_le_pi z
  have hag : dist (lobachevsky (q-p)) (lobachevsky (-p)) < ε/2 :=
    hδgood (q-p) (by constructor <;> linarith [hqπ.1, hqπ.2])
      (-p) (by constructor <;> linarith [pi_pos])
      (by simpa only [Real.dist_eq, sub_neg_eq_add, sub_add_cancel] using hqδ)
  have hqg : dist (lobachevsky q) (lobachevsky 0) < ε/2 :=
    hδgood q (by constructor <;> linarith [hqπ.1, hqπ.2, pi_pos])
      0 (by constructor <;> linarith [pi_pos]) (by simpa [Real.dist_eq] using hqδ)
  have hsplit :
      blochWigner z = (lobachevsky (q-p)-lobachevsky (-p)) - (lobachevsky q-lobachevsky 0) := by
    simp only [blochWigner, p, q, lobachevsky_zero, lobachevsky_neg, sub_zero]
    ring
  rw [blochWigner_zero, Real.dist_eq, sub_zero, hsplit]
  rw [Real.dist_eq] at hag hqg
  exact (abs_sub _ _).trans_lt (by linarith)

theorem continuous_blochWigner : Continuous blochWigner := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · simpa [hz] using continuousAt_blochWigner_zero
  by_cases ho : z = 1
  · subst z
    have h := continuousAt_blochWigner_zero.comp_of_eq
      (continuousAt_const.sub continuousAt_id : ContinuousAt (fun w : ℂ => 1-w) 1)
      (sub_self (1:ℂ))
    change ContinuousAt (fun w : ℂ => blochWigner (1-w)) 1 at h
    have h' : ContinuousAt (fun w : ℂ => -blochWigner w) 1 := by
      simpa only [blochWigner_one_sub] using h
    have hh : ContinuousAt (fun w : ℂ => - -blochWigner w) 1 := h'.neg
    simpa only [neg_neg] using hh
  exact continuousAt_blochWigner_nonzero_one hz (sub_ne_zero.mpr (Ne.symm ho))


private theorem eq_of_hasDerivAt_zero_off_finite {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (bad : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → HasDerivAt f 0 t) : f a = f b := by
  classical
  induction bad using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl | hab
    · rfl
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hc
      (fun t ht => hd t ht (by simp))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp heq.symm).resolve_right
      (sub_ne_zero.mpr hab.ne'))).symm
  | insert c s hcs ih =>
    by_cases hca : c ∈ Ioo a b
    · have hl : f a = f c := ih hca.1.le (hc.mono (Icc_subset_Icc_right hca.2.le))
        (fun t ht hts => hd t ⟨ht.1, ht.2.trans hca.2⟩ (by simp [ht.2.ne, hts]))
      have hr : f c = f b := ih hca.2.le (hc.mono (Icc_subset_Icc_left hca.1.le))
        (fun t ht hts => hd t ⟨hca.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hts]))
      exact hl.trans hr
    · exact ih hab hc (fun t ht hts => hd t ht (by
        have htc : t ≠ c := fun h => hca (h ▸ ht)
        simp [htc, hts]))


private theorem finite_radial_nonreal_exceptions (c a b : ℂ) (u : ℝ)
    (h : ((a+(u : ℂ)*b)/(1-(u : ℂ)*c)).im ≠ 0) :
    {r : ℝ | 1-(r : ℂ)*c ≠ 0 ∧ ((a+(r : ℂ)*b)/(1-(r : ℂ)*c)).im = 0}.Finite := by
  let p : Polynomial ℝ := Polynomial.C a.im +
    Polynomial.C (b.im - a.im*c.re + a.re*c.im) * Polynomial.X +
    Polynomial.C (b.re*c.im - b.im*c.re) * Polynomial.X^2
  have eval (r : ℝ) :
      p.eval r = (a+(r : ℂ)*b).im * (1-(r : ℂ)*c).re -
        (a+(r : ℂ)*b).re * (1-(r : ℂ)*c).im := by
    simp [p, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
      Complex.add_re]
    ring
  have him (r : ℝ) :
      ((a+(r : ℂ)*b)/(1-(r : ℂ)*c)).im = p.eval r / Complex.normSq (1-(r : ℂ)*c) := by
    rw [Complex.div_im, eval, sub_div]
  have hp : p ≠ 0 := by
    intro hp0
    rw [him, hp0, Polynomial.eval_zero, zero_div] at h
    exact h rfl
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  rintro r ⟨hr, hi⟩
  rw [him, div_eq_zero_iff] at hi
  exact hi.resolve_right (Complex.normSq_pos.mpr hr).ne'

/-- The five-term identity for radial paths with nonreal first, second and product
arguments and a nonreal first quotient at the terminal point. The second quotient
may be real at the terminal point. -/
theorem fiveTermResidual_eq_zero (x y : ℂ) (hx : x.im ≠ 0) (hy : y.im ≠ 0)
    (hxy : (x*y).im ≠ 0) (hR : (x*(1-y)/(1-x*y)).im ≠ 0) :
    fiveTermResidual x y = 0 := by
  classical
  let c := x*y
  let f : ℝ → ℂ := fun r => (r : ℂ) * x
  let g : ℝ → ℂ := fun _ => y
  have hden (r : ℝ) : 1-(r : ℂ)*c ≠ 0 := by
    by_cases hr : r = 0
    · simp [hr]
    · apply complex_ne_zero_of_im_ne_zero
      simpa only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_sub, neg_ne_zero] using (mul_ne_zero hr hxy : r * c.im ≠ 0)
  let R (r : ℝ) := f r*(1-y)/(1-f r*y)
  let S (r : ℝ) := y*(1-f r)/(1-f r*y)
  have rEq (r : ℝ) : R r = (0+(r : ℂ)*(x*(1-y)))/(1-(r : ℂ)*c) := by
    simp only [R, f, c, zero_add, mul_assoc]
  have sEq (r : ℝ) : S r = (y+(r : ℂ)*(-c))/(1-(r : ℂ)*c) := by
    unfold S f c
    congr 1 <;> ring
  have hbR : {r : ℝ | (R r).im = 0}.Finite := by
    apply (finite_radial_nonreal_exceptions c 0 (x*(1-y)) 1 (by
      simpa [c] using hR)).subset
    intro r hr
    exact ⟨hden r, by rwa [← rEq]⟩
  have hbS : {r : ℝ | (S r).im = 0}.Finite := by
    apply (finite_radial_nonreal_exceptions c y (-c) 0 (by simpa using hy)).subset
    intro r hr
    exact ⟨hden r, by rwa [← sEq]⟩
  have hf (r : ℝ) : HasDerivAt f x r := by
    have hr : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)
    simpa [f] using hr.mul_const x
  have hprod (r : ℝ) : (f r*y).im = r*c.im := by
    rw [show f r*y = (r : ℂ)*c by simp only [f, c, mul_assoc] ]
    simp [Complex.mul_im]
  have hcont : Continuous (fun r => fiveTermResidual (f r) (g r)) := by
    rw [continuous_iff_continuousAt]
    intro r
    have cf := (hf r).continuousAt
    have cg : ContinuousAt g r := continuousAt_const
    have cp := cf.mul cg
    have hh : 1-f r*g r ≠ 0 := by simpa only [c, f, g, mul_assoc] using hden r
    have c₁ : ContinuousAt (fun _ : ℝ => (1:ℂ)) r := continuousAt_const
    have cq := c₁.sub cp
    have cr := (cf.mul (c₁.sub cg)).div cq hh
    have cs := (cg.mul (c₁.sub cf)).div cq hh
    exact ((((continuous_blochWigner.continuousAt.comp cf).add
      (continuous_blochWigner.continuousAt.comp cg)).sub
      (continuous_blochWigner.continuousAt.comp cp)).sub
      (continuous_blochWigner.continuousAt.comp cr)).sub
      (continuous_blochWigner.continuousAt.comp cs)
  have he := eq_of_hasDerivAt_zero_off_finite zero_le_one hcont.continuousOn
    (hbR.toFinset ∪ hbS.toFinset) (fun r hr hb => by
      have hnR : (R r).im ≠ 0 := fun h => hb (Finset.mem_union_left _
        (hbR.mem_toFinset.mpr h))
      have hnS : (S r).im ≠ 0 := fun h => hb (Finset.mem_union_right _
        (hbS.mem_toFinset.mpr h))
      have hn : (f r).im ≠ 0 := by simpa [f, Complex.mul_im] using mul_ne_zero hr.1.ne' hx
      exact fiveTermResidual_hasDerivAt (hf r) (hasDerivAt_const r y)
        hn hy (by rw [show (f r*g r).im = r*c.im from hprod r]; exact mul_ne_zero hr.1.ne' hxy)
        hnR hnS)
  simpa [f, g, fiveTermResidual] using he.symm


theorem blochWigner_inv (z : ℂ) : blochWigner z⁻¹ = -blochWigner z := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases h₁ : z = 1
  · simp [h₁]
  have h₀ : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  have he : 1-z⁻¹ = -((1-z)/z) := by field_simp; ring
  have hq : (((1-z⁻¹).arg : ℝ) : Real.Angle) =
      (((1-z).arg-z.arg+π : ℝ) : Real.Angle) := by
    rw [he, Complex.arg_neg_coe_angle (div_ne_zero h₀ hz), Complex.arg_div_coe_angle h₀ hz,
      Real.Angle.coe_add, Real.Angle.coe_sub]
  have hp : ((z⁻¹.arg : ℝ) : Real.Angle) = ((-z.arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_neg, Complex.arg_inv_coe_angle]
  have hqp : (((1-z⁻¹).arg-(z⁻¹).arg : ℝ) : Real.Angle) =
      (((1-z).arg+π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, hq, hp]
    rw [Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_neg, Real.Angle.coe_add]
    abel
  unfold blochWigner
  rw [lobachevsky_of_angle_eq hp, lobachevsky_of_angle_eq hq, lobachevsky_of_angle_eq hqp,
    lobachevsky_periodic, lobachevsky_periodic, lobachevsky_neg]
  ring

private theorem lobachevsky_arg_real_mul (c : ℝ) (z : ℂ) (hc : c ≠ 0) (hz : z ≠ 0) :
    lobachevsky (Complex.arg ((c : ℂ)*z)) = lobachevsky z.arg := by
  rcases lt_or_gt_of_ne hc with h | h
  · have he : (c : ℂ)*z = -(((-c : ℝ) : ℂ)*z) := by simp
    rw [he]
    have hn : ((-c : ℝ) : ℂ)*z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hc)) hz
    rw [lobachevsky_of_angle_eq (b := ((((-c : ℝ) : ℂ)*z).arg+π)) (by
          rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle hn]),
        lobachevsky_periodic, Complex.arg_real_mul z (neg_pos.mpr h)]
  · rw [Complex.arg_real_mul z h]

noncomputable def circlePoint (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ)*Complex.I)

private theorem circlePoint_ne_zero (x : ℝ) : circlePoint x ≠ 0 := Complex.exp_ne_zero _

private theorem circlePoint_arg (x : ℝ) : ((circlePoint x).arg : Real.Angle) = (x : Real.Angle) := by
  simpa only [circlePoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Real.Angle.cos_coe, ← Real.Angle.sin_coe] using
    Complex.arg_cos_add_sin_mul_I_coe_angle (x : Real.Angle)

theorem circlePoint_add (x y : ℝ) : circlePoint (x+y) = circlePoint x * circlePoint y := by
  simp only [circlePoint, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem circlePoint_re (x : ℝ) : (circlePoint x).re = cos x := by
  simp [circlePoint, Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem circlePoint_im (x : ℝ) : (circlePoint x).im = sin x := by
  simp [circlePoint, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem one_sub_circlePoint (x : ℝ) :
    1 - circlePoint (2*x) = ((2*sin x : ℝ) : ℂ) * circlePoint (x-π/2) := by
  have h₁ : circlePoint (π/2) = Complex.I := by
    apply Complex.ext
    · simp [circlePoint_re]
    · simp [circlePoint_im]
  have h₂ : circlePoint (x-π/2) * Complex.I = circlePoint x := by
    rw [← h₁, ← circlePoint_add]
    congr 1
    ring
  have h₃ : circlePoint (x-π/2) = -(circlePoint x * Complex.I) := by
    rw [← h₂]
    simp [mul_assoc]
  rw [h₃, show 2*x = x+x by ring, circlePoint_add]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, circlePoint_re, circlePoint_im]
    simp only [← Complex.ofReal_sin, Complex.ofReal_re]
    nlinarith [sin_sq_add_cos_sq x]
  · simp [Complex.mul_re, Complex.mul_im, circlePoint_re, circlePoint_im]
    simp only [← Complex.ofReal_sin, Complex.ofReal_re]
    ring

private theorem lobachevsky_of_angle_eq_add_pi {a b : ℝ}
    (h : (a : Real.Angle) = ((b+π : ℝ) : Real.Angle)) : lobachevsky a = lobachevsky b :=
  (lobachevsky_of_angle_eq h).trans (lobachevsky_periodic b)

/-- On the unit circle the Bloch–Wigner angle formula is twice the Lobachevsky integral. -/
theorem blochWigner_circlePoint (x : ℝ) : blochWigner (circlePoint (2*x)) = 2*lobachevsky x := by
  by_cases hx : sin x = 0
  · obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hx
    have hL : lobachevsky x = 0 := by
      rw [← hn]
      simpa [zsmul_eq_mul] using lobachevsky_periodic.zsmul n 0
    have hC : circlePoint (2*x) = 1 := by
      have hI : (circlePoint (2*x)).im = 0 := by
        simp [circlePoint_im, sin_two_mul, hx]
      have hc : cos x ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq x]
      have hRe : (circlePoint (2*x)).re = 1 := by
        rw [circlePoint_re, cos_two_mul, hc]
        norm_num
      exact Complex.ext hRe hI
    simp [hC, hL]
  have hp := circlePoint_arg (2*x)
  let q := (1-circlePoint (2*x)).arg
  have hqL : lobachevsky q = lobachevsky (x-π/2) := by
    change lobachevsky (1-circlePoint (2*x)).arg = _
    rw [one_sub_circlePoint, lobachevsky_arg_real_mul _ _ (mul_ne_zero (by norm_num) hx)
      (circlePoint_ne_zero _)]
    exact lobachevsky_of_angle_eq (circlePoint_arg _)
  have hqpL : lobachevsky (q-(circlePoint (2*x)).arg) = lobachevsky (-(x+π/2)) := by
    let z := circlePoint (x-π/2)
    have hz : z ≠ 0 := circlePoint_ne_zero _
    have he : 1-circlePoint (2*x) = ((2*sin x : ℝ) : ℂ)*z := one_sub_circlePoint x
    have hsub : (((x-π/2)-2*x : ℝ) : Real.Angle) = ((-(x+π/2) : ℝ) : Real.Angle) := by
      congr 1
      ring
    rcases lt_or_gt_of_ne hx with hs | hs
    · have hpos : 0 < -(2*sin x) := by linarith
      have hneg : 1-circlePoint (2*x) = -(((-(2*sin x) : ℝ) : ℂ)*z) := by simpa using he
      apply lobachevsky_of_angle_eq_add_pi
      change (((1-circlePoint (2*x)).arg-(circlePoint (2*x)).arg : ℝ) : Real.Angle) = _
      rw [Real.Angle.coe_sub, hneg, Complex.arg_neg_coe_angle
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hz),
        Complex.arg_real_mul z hpos, hp, show (z.arg : Real.Angle) = (↑(x-π/2) : Real.Angle)
          from circlePoint_arg _, Real.Angle.coe_add]
      calc
        _ = ((↑(x-π/2) : Real.Angle) - ↑(2*x)) + ↑π := by abel
        _ = _ := by rw [← Real.Angle.coe_sub, hsub]
    · apply lobachevsky_of_angle_eq
      change (((1-circlePoint (2*x)).arg-(circlePoint (2*x)).arg : ℝ) : Real.Angle) = _
      rw [Real.Angle.coe_sub, he, Complex.arg_real_mul z (by positivity), hp,
        show (z.arg : Real.Angle) = (↑(x-π/2) : Real.Angle) from circlePoint_arg _,
        ← Real.Angle.coe_sub, hsub]
  unfold blochWigner
  change lobachevsky (circlePoint (2*x)).arg + lobachevsky (q-(circlePoint (2*x)).arg) -
    lobachevsky q = _
  rw [lobachevsky_of_angle_eq hp, hqpL, hqL, lobachevsky_neg, lobachevsky_duplication,
    show x-π/2 = (x+π/2)-π by ring, lobachevsky_sub_pi]
  ring


end EgorovVesnin
