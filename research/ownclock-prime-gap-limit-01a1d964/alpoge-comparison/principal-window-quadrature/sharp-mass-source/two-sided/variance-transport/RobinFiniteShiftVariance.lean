import D5.S3.Arith.Robin.CompleteMertensPeak
import D5.S3.Weil.Mertens.CompleteChebyshevTailIdentity
import D5.S3.Weil.Mertens.WeightedPrimeLimit
import D5.S3.Weil.Mertens.WeightedTailInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
Source draft for equation (1) of `../variance-finite-shift-proof.txt` and
its centered variance estimate. The log shift is fixed at one.
Lean elaboration is unverified.
-/

set_option autoImplicit false

namespace RobinFiniteShiftVariance

open Real Set MeasureTheory
open D5.S3.Arith.Robin.CompleteMertensPeak (psiErrorKernel Q U)
open D5.S3.Weil.Mertens
open WeightedTailTransport (weightedTail)

noncomputable section

/-- The actual Chebyshev error kernel `(ψ(x) - x) / x²`. -/
abbrev K := psiErrorKernel

/-- The tail with logarithmic weight `(1 + log x) / (log x)²`. -/
abbrev W := weightedTail K

private abbrev inverseWeight := WeightedTailInverse.a
private abbrev inverseDensity := WeightedTailInverse.v

/-- The logarithmic derivative of `t² / (1 + t)` for positive `t`. -/
def logSlope (t : ℝ) : ℝ := 2 / t - 1 / (1 + t)

def weight (u t : ℝ) : ℝ := logSlope t * exp ((u - t) / 2)

def f (u : ℝ) : ℝ := -(inverseWeight (exp u) * exp (u / 2) * W (exp u))

def H (u : ℝ) : ℝ := exp (-1) * U (exp (u + 1)) - U (exp u)

def normalizedShift (u : ℝ) : ℝ := exp (-u / 2) * H u

private lemma kernel_integrable : IntegrableOn K (Ioi (1 : ℝ)) :=
  WeightedPrimeLimit.chebyshev_error_kernel_integrable

private lemma kernel_integrable_at {x : ℝ} (hx : 2 ≤ x) : IntegrableOn K (Ioi x) :=
  kernel_integrable.mono_set (Ioi_subset_Ioi (by linarith))

private lemma two_le_exp {u : ℝ} (hu : 1 ≤ u) : 2 ≤ exp u :=
  exp_one_gt_two.le.trans (exp_le_exp.mpr hu)

private lemma W_continuous : ContinuousOn W (Ici (2 : ℝ)) :=
  (WeightedTailTransport.transport (le_refl (2 : ℝ))
    (kernel_integrable_at le_rfl)).1.continuousOn_Ici_primitive_Ioi

private lemma inverseDensity_continuous : ContinuousOn inverseDensity (Ici (2 : ℝ)) := by
  intro x hx
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) (show 2 ≤ x from hx)
  have hx0 := zero_lt_one.trans hx1
  have hl := log_pos hx1
  have hden : 1 + log x ≠ 0 := by linarith
  have hc := continuousAt_log hx0.ne'
  exact ((hc.mul (hc.add_const 2)).div
    (continuousAt_id.mul ((hc.const_add 1).pow 2))
    (mul_ne_zero hx0.ne' (pow_ne_zero 2 hden))).continuousWithinAt

private lemma f_continuous : ContinuousOn f (Ici (1 : ℝ)) := by
  have hA : ContinuousOn (fun t : ℝ => t ^ 2 / (1 + t)) (Ici 1) :=
    (continuousOn_id.pow 2).div (continuousOn_const.add continuousOn_id)
      (fun t ht => by change 1 ≤ t at ht; linarith)
  have hE : Continuous (fun t : ℝ => exp (t / 2)) :=
    continuous_exp.comp (continuous_id.div_const 2)
  have hW := W_continuous.comp continuous_exp.continuousOn
    (show MapsTo exp (Ici (1 : ℝ)) (Ici (2 : ℝ)) from fun _ ht => two_le_exp ht)
  simpa only [f, inverseWeight, WeightedTailInverse.a, log_exp, Function.comp_apply] using
    ((hA.mul hE.continuousOn).mul hW).neg

/-- Subtract the two inverse formulas. Only the interval between the
two evaluation points survives in the correction. -/
theorem tail_sub {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Q x - Q y = inverseWeight x * W x - inverseWeight y * W y +
      ∫ t in x..y, inverseDensity t * W t := by
  have hy := hx.trans hxy
  obtain ⟨hI, hQx⟩ := WeightedTailInverse.inverse hx (kernel_integrable_at hx)
  obtain ⟨_, hQy⟩ := WeightedTailInverse.inverse hy (kernel_integrable_at hy)
  change Q x = inverseWeight x * W x +
    (∫ t in Ioi x, inverseDensity t * W t) at hQx
  change Q y = inverseWeight y * W y +
    (∫ t in Ioi y, inverseDensity t * W t) at hQy
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hI hxy
  linarith only [hQx, hQy, hsplit]

/-- The Jacobian times the physical derivative is the log derivative
times the reciprocal Robin weight. -/
private lemma inverseDensity_exp_mul {t : ℝ} (ht : 0 < t) :
    inverseDensity (exp t) * exp t = logSlope t * inverseWeight (exp t) := by
  have h1 : 1 + t ≠ 0 := by linarith
  simp only [inverseDensity, inverseWeight, WeightedTailInverse.v, WeightedTailInverse.a,
    logSlope, log_exp]
  field_simp [(exp_pos t).ne', ht.ne', h1] <;> ring

private lemma exp_weight_mul (u t : ℝ) :
    exp ((u - t) / 2) * exp (t / 2) = exp (u / 2) := by
  rw [← exp_add]
  congr 1
  ring

/-- Convert the finite inverse correction with the actual exponential Jacobian. -/
private lemma log_integral_correction {u : ℝ} (hu : 1 ≤ u) :
    exp (u / 2) * (∫ x in exp u..exp (u + 1), inverseDensity x * W x) =
      -(∫ t in u..u + 1, weight u t * f t) := by
  have hle : u ≤ u + 1 := by linarith
  have hcont : ContinuousOn (fun x => inverseDensity x * W x) (exp '' uIcc u (u + 1)) :=
    (inverseDensity_continuous.mul W_continuous).mono (by
      rintro _ ⟨t, ht, rfl⟩
      rw [uIcc_of_le hle] at ht
      exact two_le_exp (hu.trans ht.1))
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := u) (b := u + 1) (f := exp) (f' := exp)
    (fun t _ => hasDerivAt_exp t) continuous_exp.continuousOn hcont
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hle]
  intro t ht
  have ht0 := zero_lt_one.trans_le (hu.trans ht.1)
  change exp (u / 2) * ((inverseDensity (exp t) * W (exp t)) * exp t) =
    -(weight u t * f t)
  calc
    _ = exp (u / 2) * ((inverseDensity (exp t) * exp t) * W (exp t)) := by ring
    _ = exp (u / 2) * ((logSlope t * inverseWeight (exp t)) * W (exp t)) := by
      rw [inverseDensity_exp_mul ht0]
    _ = _ := by
      unfold weight f
      rw [← exp_weight_mul u t]
      ring

private lemma U_eq_neg_mul_Q {x : ℝ} (hx : 2 ≤ x) : U x = -(x * Q x) := by
  have hQ := CompleteChebyshevTailIdentity.complete_chebyshev_tail_identity
    kernel_integrable hx
  change Q x = _ at hQ
  have hx0 : x ≠ 0 := by linarith
  rw [hQ]
  unfold U
  field_simp [hx0] <;> ring

private lemma normalizedShift_eq_tail_sub {u : ℝ} (hu : 1 ≤ u) :
    normalizedShift u = exp (u / 2) * (Q (exp u) - Q (exp (u + 1))) := by
  have hu' : 1 ≤ u + 1 := by linarith
  have hshift : exp (-1) * exp (u + 1) = exp u := by
    rw [← exp_add]
    congr 1
    ring
  have hscale : exp (-u / 2) * exp u = exp (u / 2) := by
    rw [← exp_add]
    congr 1
    ring
  have hH : H u = exp u * (Q (exp u) - Q (exp (u + 1))) := by
    unfold H
    rw [U_eq_neg_mul_Q (two_le_exp hu), U_eq_neg_mul_Q (two_le_exp hu')]
    calc
      _ = exp u * Q (exp u) -
          (exp (-1) * exp (u + 1)) * Q (exp (u + 1)) := by ring
      _ = _ := by rw [hshift]; ring
  rw [normalizedShift, hH, ← mul_assoc, hscale]

/-- Exact normalized transport for the actual Robin tail and a unit log shift. -/
theorem finite_shift_identity {u : ℝ} (hu : 1 ≤ u) :
    normalizedShift u = exp (-(1 : ℝ) / 2) * f (u + 1) - f u -
      ∫ t in u..u + 1, weight u t * f t := by
  have hle : exp u ≤ exp (u + 1) := exp_le_exp.mpr (by linarith)
  have hnext : exp (-(1 : ℝ) / 2) * exp ((u + 1) / 2) = exp (u / 2) := by
    rw [← exp_add]
    congr 1
    ring
  have hends : exp (u / 2) *
      (inverseWeight (exp u) * W (exp u) -
        inverseWeight (exp (u + 1)) * W (exp (u + 1))) =
      exp (-(1 : ℝ) / 2) * f (u + 1) - f u := by
    unfold f
    rw [← hnext]
    ring
  rw [normalizedShift_eq_tail_sub hu, tail_sub (two_le_exp hu) hle,
    mul_add, hends, log_integral_correction hu] <;> simp only [sub_eq_add_neg]

private lemma logSlope_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ logSlope t := by
  have ht0 := zero_lt_one.trans_le ht
  have h1 : 0 < 1 + t := by linarith
  unfold logSlope
  exact sub_nonneg.mpr ((div_le_div_iff₀ h1 ht0).2 (by linarith))

private lemma logSlope_le_two {t : ℝ} (ht : 1 ≤ t) : logSlope t ≤ 2 := by
  have ht0 := zero_lt_one.trans_le ht
  have h1 : 0 < 1 + t := by linarith
  have hdiv : 2 / t ≤ 2 := (div_le_iff₀ ht0).2 (by linarith)
  exact (sub_le_self _ (div_nonneg zero_le_one h1.le)).trans hdiv

private lemma weight_bounds {u t : ℝ} (hu : 1 ≤ u) (hut : u ≤ t) :
    0 ≤ weight u t ∧ weight u t ≤ 2 := by
  have hSlope := logSlope_nonneg (hu.trans hut)
  have hexp : exp ((u - t) / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact ⟨mul_nonneg hSlope (exp_pos _).le,
    (mul_le_of_le_one_right hSlope hexp).trans (logSlope_le_two (hu.trans hut))⟩

private lemma weight_continuous (u : ℝ) : ContinuousOn (weight u) (Ici (1 : ℝ)) := by
  have h1 : ContinuousOn (fun t : ℝ => 2 / t) (Ici 1) :=
    continuousOn_const.div continuousOn_id (fun t ht => by
      change 1 ≤ t at ht
      linarith)
  have h2 : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (Ici 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
      change 1 ≤ t at ht
      linarith)
  have hE : Continuous (fun t : ℝ => exp ((u - t) / 2)) :=
    continuous_exp.comp ((continuous_const.sub continuous_id).div_const 2)
  exact (h1.sub h2).mul hE.continuousOn

private lemma normalizedShift_continuous :
    ContinuousOn normalizedShift (Ici (1 : ℝ)) := by
  have hQ : ContinuousOn Q (Ici (2 : ℝ)) :=
    (kernel_integrable_at le_rfl).continuousOn_Ici_primitive_Ioi
  have hE : Continuous (fun t : ℝ => exp (t / 2)) :=
    continuous_exp.comp (continuous_id.div_const 2)
  have hE' : Continuous (fun t : ℝ => exp (t + 1)) :=
    continuous_exp.comp (continuous_id.add_const 1)
  have hleft := hQ.comp continuous_exp.continuousOn
    (show MapsTo exp (Ici (1 : ℝ)) (Ici (2 : ℝ)) from fun _ ht => two_le_exp ht)
  have hright := hQ.comp hE'.continuousOn
    (show MapsTo (fun t : ℝ => exp (t + 1)) (Ici (1 : ℝ)) (Ici (2 : ℝ)) from
      fun t ht => two_le_exp (by change 1 ≤ t at ht; linarith))
  exact (hE.continuousOn.mul (hleft.sub hright)).congr
    (fun _ ht => normalizedShift_eq_tail_sub ht)

/-- Response of the unit-shift operator to the constant profile one. -/
private def meanResponse (u : ℝ) : ℝ :=
  exp (-(1 : ℝ) / 2) - 1 - ∫ t in u..u + 1, weight u t

private lemma meanResponse_neg {u : ℝ} (hu : 1 ≤ u) : meanResponse u < 0 := by
  have hunit : u ≤ u + 1 := by linarith
  have hI : 0 ≤ ∫ t in u..u + 1, weight u t :=
    intervalIntegral.integral_nonneg hunit (fun t ht => (weight_bounds hu ht.1).1)
  have hlt : exp (-(1 : ℝ) / 2) < 1 := exp_lt_one_iff.mpr (by norm_num)
  unfold meanResponse
  linarith only [hI, hlt]

private lemma centered_shift {u : ℝ} (hu : 1 ≤ u) (c : ℝ) :
    normalizedShift u =
      c * meanResponse u + (exp (-(1 : ℝ) / 2) * (f (u + 1) - c) - (f u - c) -
        ∫ t in u..u + 1, weight u t * (f t - c)) := by
  have hunit : u ≤ u + 1 := by linarith
  have hW := (weight_continuous u).mono
    (show Icc u (u + 1) ⊆ Ici (1 : ℝ) from fun _ ht => hu.trans ht.1)
  have hf := f_continuous.mono
    (show Icc u (u + 1) ⊆ Ici (1 : ℝ) from fun _ ht => hu.trans ht.1)
  have hsplit : (∫ t in u..u + 1, weight u t * (f t - c)) =
      (∫ t in u..u + 1, weight u t * f t) - (∫ t in u..u + 1, weight u t) * c := by
    simp only [mul_sub, intervalIntegral.integral_sub
      ((hW.mul hf).intervalIntegrable_of_Icc hunit)
      ((hW.mul continuousOn_const).intervalIntegrable_of_Icc hunit),
      intervalIntegral.integral_mul_const]
  rw [finite_shift_identity hu, hsplit, meanResponse]
  ring

/-- Pointwise control of the chosen sign by the centered profile.
The integral over the unit shift is bounded by twice the outer absolute mass. -/
private lemma centered_positive_part_le {a u B c e : ℝ}
    (ha : 1 ≤ a) (hau : a ≤ u) (huB : u + 1 ≤ B) (he : |e| = 1) (hec : 0 ≤ e * c) :
    max (e * normalizedShift u) 0 ≤
      |f (u + 1) - c| + |f u - c| + 2 * (∫ t in a..B, |f t - c|) := by
  let g : ℝ → ℝ := fun t => f t - c
  let M : ℝ := ∫ t in a..B, |g t|
  let J : ℝ := ∫ t in u..u + 1, weight u t * g t
  let R : ℝ := exp (-(1 : ℝ) / 2) * g (u + 1) - g u - J
  change max (e * normalizedShift u) 0 ≤ |g (u + 1)| + |g u| + 2 * M
  have hu := ha.trans hau
  have hunit : u ≤ u + 1 := by linarith
  have hab := hau.trans (hunit.trans huB)
  have hg : ContinuousOn g (Ici (1 : ℝ)) := f_continuous.sub continuousOn_const
  have hg_outer := (hg.mono
    (show Icc a B ⊆ Ici (1 : ℝ) from fun _ ht => ha.trans ht.1)).abs
  have hJabs : |J| ≤ 2 * M := by
    have hsub : Icc u (u + 1) ⊆ Ici (1 : ℝ) := fun _ ht => hu.trans ht.1
    have hprod := ((weight_continuous u).mono hsub).mul (hg.mono hsub)
    have hc : ContinuousOn (fun t => 2 * |g t|) (Icc u (u + 1)) :=
      continuousOn_const.mul (hg.mono hsub).abs
    calc
      |J| ≤ ∫ t in u..u + 1, |weight u t * g t| :=
        intervalIntegral.abs_integral_le_integral_abs hunit
      _ ≤ ∫ t in u..u + 1, 2 * |g t| := by
        apply intervalIntegral.integral_mono_on hunit
          (hprod.abs.intervalIntegrable_of_Icc hunit) (hc.intervalIntegrable_of_Icc hunit)
        intro t ht
        obtain ⟨h0, h2⟩ := weight_bounds hu ht.1
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = 2 * (∫ t in u..u + 1, |g t|) := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hau hunit huB
          (Filter.Eventually.of_forall (fun t => abs_nonneg (g t)))
          (hg_outer.intervalIntegrable_of_Icc hab)) (by norm_num)
  have hcoeff : exp (-(1 : ℝ) / 2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hR : |R| ≤ |g (u + 1)| + |g u| + 2 * M := by
    dsimp only [R]
    refine (abs_sub _ _).trans (add_le_add ?_ hJabs)
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  have hbase : e * (c * meanResponse u) ≤ 0 := by
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hec (meanResponse_neg hu).le
  apply max_le
  · calc
      e * normalizedShift u = e * (c * meanResponse u) + e * R := by
        rw [centered_shift hu c]
        change e * (c * meanResponse u + R) = _
        rw [mul_add]
      _ ≤ e * R := by linarith only [hbase]
      _ ≤ |e * R| := le_abs_self _
      _ = |R| := by rw [abs_mul, he, one_mul]
      _ ≤ _ := hR
  · have hM : 0 ≤ M := intervalIntegral.integral_nonneg_forall hab (fun t => abs_nonneg (g t))
    positivity

/-- Cauchy–Schwarz with the constant one on a finite interval. The
`MemLp` argument follows `D5/S3/Analytic/StieltjesEndpointL2.lean`. -/
private lemma integral_abs_le_sqrt {a B : ℝ} (hab : a ≤ B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a B)) :
    (∫ t in a..B, |g t|) ≤ Real.sqrt ((B - a) * (∫ t in a..B, g t ^ 2)) := by
  let μ := volume.restrict (Ioc a B)
  have mem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a B)) :
      MemLp q (ENNReal.ofReal 2) μ := by
    have hint := (hq.pow 2).intervalIntegrable_of_Icc hab (μ := volume)
    have hm : AEStronglyMeasurable q μ :=
      (hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    simpa using (memLp_two_iff_integrable_sq hm).2 hint.1
  have h1 : 0 ≤ᵐ[μ] (fun _ : ℝ => (1 : ℝ)) :=
    Filter.Eventually.of_forall (fun _ => zero_le_one)
  have hg0 : 0 ≤ᵐ[μ] (fun t => |g t|) :=
    Filter.Eventually.of_forall (fun t => abs_nonneg (g t))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    h1 hg0 (mem continuousOn_const) (mem hg.abs)
  have h :
      (∫ t in a..B, |g t|) ≤
        Real.sqrt (∫ _ in a..B, (1 : ℝ) ^ 2) * Real.sqrt (∫ t in a..B, g t ^ 2) := by
    simpa only [intervalIntegral.integral_of_le hab, μ, one_mul, Real.rpow_two,
      ← Real.sqrt_eq_rpow, sq_abs] using hcs
  simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  rwa [← Real.sqrt_mul (sub_nonneg.mpr hab)] at h

/-- Mean of the actual profile over the outer log window. -/
def outerMean (a b : ℝ) : ℝ := (∫ t in a..b * a, f t) / (b * a - a)

/-- Integrated centered variance in the outer log window. -/
def outerVariance (a b : ℝ) : ℝ := ∫ t in a..b * a, (f t - outerMean a b) ^ 2

/-- For `e = 1` or `e = -1`, the corresponding normalized sign mass. -/
def signMass (e a X : ℝ) : ℝ := ∫ u in a..X, max (e * normalizedShift u) 0

/-- The mean selects a sign on the inner window. Its mass, hence the smaller
of the two sign masses, is controlled by the centered variance on the outer window. -/
theorem min_signMass_le_variance {a b d : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hshift : d * a + 1 ≤ b * a) :
    min (signMass 1 a (d * a)) (signMass (-1) a (d * a)) ≤
      (2 + 2 * (d - 1) * a) * Real.sqrt ((b - 1) * a * outerVariance a b) := by
  let c := outerMean a b
  let M := ∫ t in a..b * a, |f t - c|
  let e : ℝ := if 0 ≤ c then 1 else -1
  have he : |e| = 1 := by
    by_cases hc : 0 ≤ c <;> simp [e, hc]
  have hec : 0 ≤ e * c := by
    by_cases hc : 0 ≤ c
    · simpa [e, hc] using hc
    · simpa [e, hc] using (le_of_not_ge hc : c ≤ 0)
  have hinner : a ≤ d * a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (zero_lt_one.trans_le ha).le
  have houter : a ≤ b * a := by linarith only [hinner, hshift]
  have hshifted : a + 1 ≤ d * a + 1 := by linarith only [hinner]
  have hg : ContinuousOn (fun t => f t - c) (Ici (1 : ℝ)) :=
    f_continuous.sub continuousOn_const
  have hgOuter := hg.mono (show Icc a (b * a) ⊆ Ici (1 : ℝ) from fun _ ht => ha.trans ht.1)
  have hI := hgOuter.abs.intervalIntegrable_of_Icc houter
  have hn : ContinuousOn (fun t => max (e * normalizedShift t) 0) (Icc a (d * a)) :=
    (continuousOn_const.mul (normalizedShift_continuous.mono
      (fun _ ht => ha.trans ht.1))).sup continuousOn_const
  have hgInner : ContinuousOn (fun t => |f t - c|) (Icc a (d * a)) :=
    hg.abs.mono (fun _ ht => ha.trans ht.1)
  have hgShift : ContinuousOn (fun t => |f (t + 1) - c|) (Icc a (d * a)) :=
    hg.abs.comp (continuous_id.add_const 1).continuousOn (fun t ht => by
      change 1 ≤ t + 1
      linarith only [ha, ht.1])
  have hmajor : signMass e a (d * a) ≤
      ∫ t in a..d * a, |f (t + 1) - c| + |f t - c| + 2 * M := by
    refine intervalIntegral.integral_mono_on hinner (hn.intervalIntegrable_of_Icc hinner)
      (((hgShift.add hgInner).add continuousOn_const).intervalIntegrable_of_Icc hinner)
      (fun t ht => ?_)
    exact centered_positive_part_le ha ht.1 (by linarith only [ht.2, hshift]) he hec
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a (b * a))] (fun t => |f t - c|) :=
    Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  have h0 : (∫ t in a..d * a, |f t - c|) ≤ M :=
    intervalIntegral.integral_mono_interval le_rfl hinner (by linarith only [hshift]) hnonneg hI
  have h1 : (∫ t in a..d * a, |f (t + 1) - c|) ≤ M := by
    rw [intervalIntegral.integral_comp_add_right (fun t => |f t - c|) 1]
    exact intervalIntegral.integral_mono_interval (by linarith) hshifted hshift hnonneg hI
  have hbound : signMass e a (d * a) ≤ (2 + 2 * (d * a - a)) * M := by
    have hL := hgShift.intervalIntegrable_of_Icc hinner
    have hR := hgInner.intervalIntegrable_of_Icc hinner
    have hC : IntervalIntegrable (fun _ : ℝ => 2 * M) volume a (d * a) :=
      intervalIntegrable_const
    calc
      _ ≤ ∫ t in a..d * a, |f (t + 1) - c| + |f t - c| + 2 * M := hmajor
      _ = (∫ t in a..d * a, |f (t + 1) - c|) +
          (∫ t in a..d * a, |f t - c|) + (d * a - a) * (2 * M) := by
        rw [intervalIntegral.integral_add (hL.add hR) hC,
          intervalIntegral.integral_add hL hR, intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ M + M + (d * a - a) * (2 * M) := add_le_add_right (add_le_add h1 h0) _
      _ = _ := by ring
  have hmin : min (signMass 1 a (d * a)) (signMass (-1) a (d * a)) ≤ signMass e a (d * a) := by
    by_cases hc : 0 ≤ c
    · rw [show e = 1 from if_pos hc]
      exact min_le_left _ _
    · rw [show e = -1 from if_neg hc]
      exact min_le_right _ _
  have hM : M ≤ Real.sqrt ((b * a - a) * outerVariance a b) :=
    integral_abs_le_sqrt houter hgOuter
  calc
    _ ≤ (2 + 2 * (d * a - a)) * M := hmin.trans hbound
    _ ≤ (2 + 2 * (d * a - a)) * Real.sqrt ((b * a - a) * outerVariance a b) :=
      mul_le_mul_of_nonneg_left hM (by linarith only [hinner])
    _ = _ := by
      rw [show b * a - a = (b - 1) * a by ring]
      congr 1
      ring

end
end RobinFiniteShiftVariance
