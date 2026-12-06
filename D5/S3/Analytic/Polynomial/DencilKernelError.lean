/- GID: D5/S3/Analytic/Polynomial/DencilKernelError
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilKernelError
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integrated beta remainder and quantitative estimates on the right half-plane. -/

module

public import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The error in Dencil's smooth beta kernel

In the coordinates of [Section 20.1](https://arxiv.org/html/2612.04540v1#S20.SS1),
the limiting profile is `(1+r)^(t-1)` and `k = n-2`. Integrating the derivative
of the principal power between the multipliers `1` and `1/y` gives a bound
in terms of a ratio of two beta masses.
-/

open Set MeasureTheory intervalIntegral Complex

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The difference between the smooth beta kernel and its scaled limiting profile. -/
def normalizedBetaError (t : ℝ) (k : ℕ) (r : ℂ) : ℂ :=
  normalizedBetaG t k r - (betaD t k : ℂ) * (1 + r) ^ ((t - 1 : ℝ) : ℂ)

private def leftWeight (t : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  y ^ ((k : ℝ) + t) * (1 - y) ^ (-t)

private def leftMass (t : ℝ) (k : ℕ) : ℝ :=
  realBetaIntegral ((k : ℝ) + 1 + t) (1 - t)

private theorem one_add_mul_re_pos {r : ℂ} (hr : 0 ≤ r.re) {a : ℝ} (ha : 0 ≤ a) :
    0 < (1 + r * (a : ℂ)).re := by
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  positivity

private theorem leftWeight_intervalIntegrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    IntervalIntegrable (leftWeight t k) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (show -1 < -t by linarith)).comp_sub_left 1
  have hw : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-t)) volume 0 1 := by
    simpa using h.symm
  exact hw.continuousOn_mul (Real.continuous_rpow_const (by positivity)).continuousOn

private theorem one_add_mul_mem_slit {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) : 1 + r * (a : ℂ) ∈ slitPlane := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  refine mem_slitPlane_iff.mpr (hr.imp (fun hre => one_add_mul_re_pos hre ha) ?_)
  intro him
  simpa [mul_im] using mul_ne_zero him h.ne'

private theorem complexBetaLeft_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (k : ℕ)
    {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) :
    IntervalIntegrable (fun y : ℝ => ((y ^ k * (1 - y) ^ (-t) : ℝ) : ℂ) *
      ((y : ℂ) + r) ^ (t : ℂ)) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (show -1 < -t by linarith)).comp_sub_left 1
  have hw : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-t)) volume 0 1 := by
    simpa using h.symm
  have hbaseCont : Continuous (fun y : ℝ => (y : ℂ) + r) :=
    continuous_ofReal.add continuous_const
  have hK : ContinuousOn (fun y : ℝ => ((y : ℂ) + r) ^ (t : ℂ)) (uIcc 0 1) := by
    intro y hy
    have hy₀ : 0 ≤ y := (by simpa only [uIcc_of_le zero_le_one] using hy : y ∈ Icc 0 1).1
    have hbase : 0 ≤ ((y : ℂ) + r).re ∨ ((y : ℂ) + r).im ≠ 0 :=
      hr.imp (fun hre => by simpa using add_nonneg hy₀ hre) (fun him => by simpa using him)
    have hc : ContinuousAt (fun z : ℂ => z ^ (t : ℂ)) ((y : ℂ) + r) :=
      continuousAt_cpow_const_of_re_pos hbase (by simpa using ht)
    exact (hc.comp_of_eq (hbaseCont.continuousAt (x := y)) rfl).continuousWithinAt
  have hi : IntervalIntegrable (fun y : ℝ => (((1 - y) ^ (-t) : ℝ) : ℂ)) volume 0 1 :=
    intervalIntegrable_iff.mpr hw.def'.ofReal
  simpa only [ofReal_mul, ofReal_pow, Pi.pow_apply] using
    (hi.continuousOn_mul (continuous_ofReal.pow k).continuousOn).mul_continuousOn hK

private theorem leftWeight_mass (t : ℝ) (k : ℕ) :
    (∫ y : ℝ in 0..1, leftWeight t k y) = leftMass t k := by
  simp only [leftWeight, leftMass, realBetaIntegral,
    show (k : ℝ) + 1 + t - 1 = k + t by ring, show 1 - t - 1 = -t by ring]

private theorem cpow_multiplier_sub_eq_integral {t : ℝ} {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0)
    {A : ℝ} (hA : 1 ≤ A) :
    (1 + r * (A : ℂ)) ^ (t : ℂ) - (1 + r) ^ (t : ℂ) =
      (t : ℂ) * r * ∫ a : ℝ in 1..A, (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ) := by
  have hslit (a : ℝ) (ha : a ∈ uIcc 1 A) : 1 + r * (a : ℂ) ∈ slitPlane := by
    rw [uIcc_of_le hA] at ha
    exact one_add_mul_mem_slit hr (zero_le_one.trans ha.1)
  have hbaseCont : Continuous (fun a : ℝ => 1 + r * (a : ℂ)) :=
    continuous_const.add (continuous_const.mul continuous_ofReal)
  have hcont : ContinuousOn
      (fun a : ℝ => (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ)) (uIcc 1 A) := by
    intro a ha
    have hc : ContinuousAt (fun z : ℂ => z ^ ((t - 1 : ℝ) : ℂ)) (1 + r * (a : ℂ)) :=
      continuousAt_cpow_const (hslit a ha)
    exact (hc.comp_of_eq (hbaseCont.continuousAt (x := a)) rfl).continuousWithinAt
  have hderiv (a : ℝ) (ha : a ∈ uIcc 1 A) :
      HasDerivAt (fun x : ℝ => (1 + r * (x : ℂ)) ^ (t : ℂ))
        ((t : ℂ) * r * (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ)) a := by
    have hd := ((hasDerivAt_id (a : ℂ)).const_mul r).const_add 1
    simpa only [id_eq, mul_one, ofReal_sub, ofReal_one, mul_assoc, mul_comm, mul_left_comm] using
      (hd.cpow_const (c := (t : ℂ)) (hslit a ha)).comp_ofReal
  have h := integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.mul hcont).intervalIntegrable)
  simpa only [intervalIntegral.integral_const_mul, ofReal_one, mul_one] using h.symm

private theorem normalizedBetaError_eq_integral_of_re_or_im {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) :
    let scale := (t : ℂ) * r
    normalizedBetaError t k r =
      (betaD t k : ℂ) / (1 + r) / (realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) : ℂ) *
        ∫ y : ℝ in 0..1, ((y ^ ((k : ℝ) + t) * (1 - y) ^ (-t) : ℝ) : ℂ) *
          (scale * ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ)) := by
  change normalizedBetaError t k r =
    (betaD t k : ℂ) / (1 + r) / (leftMass t k : ℂ) *
      ∫ y : ℝ in 0..1, (leftWeight t k y : ℂ) *
        ((t : ℂ) * r *
          ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ))
  have hden : 1 + r ≠ 0 :=
    slitPlane_ne_zero (by simpa using one_add_mul_mem_slit hr zero_le_one)
  have hw := leftWeight_intervalIntegrable ht ht₁ k
  have hwC : IntervalIntegrable (fun y => (leftWeight t k y : ℂ)) volume 0 1 :=
    intervalIntegrable_iff.mpr hw.def'.ofReal
  have hmass : (leftMass t k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (by
    unfold leftMass
    rw [realBetaIntegral_eq_gamma (by positivity) (sub_pos.mpr ht₁)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (sub_pos.mpr ht₁)))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))))
  have hpow : (1 + r) ^ ((t - 1 : ℝ) : ℂ) = (1 + r) ^ (t : ℂ) / (1 + r) := by
    rw [ofReal_sub, ofReal_one, cpow_sub _ _ hden, cpow_one]
  have hI :
      (∫ y : ℝ in 0..1, (leftWeight t k y : ℂ) *
        ((t : ℂ) * r *
          ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ))) =
        complexBetaLeft t k r - (leftMass t k : ℂ) * (1 + r) ^ (t : ℂ) := by
    unfold complexBetaLeft
    rw [← leftWeight_mass, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (complexBetaLeft_integrable ht ht₁ k hr) (hwC.mul_const _)]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    dsimp only
    have hA : 1 ≤ 1 / y := (le_div_iff₀ hy.1).mpr (by simpa using hy.2.le)
    rw [← cpow_multiplier_sub_eq_integral hr hA, ofReal_div, ofReal_one]
    have hbase : 1 + r * (1 / (y : ℂ)) ≠ 0 := slitPlane_ne_zero <| by
      simpa only [ofReal_div, ofReal_one] using one_add_mul_mem_slit hr (zero_le_one.trans hA)
    have hmul : (y : ℂ) * (1 + r * (1 / (y : ℂ))) = (y : ℂ) + r := by
      field_simp [ofReal_ne_zero.mpr hy.1.ne']
    have hfactor : ((y : ℂ) + r) ^ (t : ℂ) =
        (y ^ t : ℝ) * (1 + r * (1 / (y : ℂ))) ^ (t : ℂ) := by
      have hyne : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.1.ne'
      rw [← hmul, Complex.cpow_def_of_ne_zero (mul_ne_zero hyne hbase),
        Complex.log_ofReal_mul hy.1 hbase, add_mul, Complex.exp_add,
        Complex.ofReal_log hy.1.le, ← Complex.cpow_def_of_ne_zero hyne,
        ← Complex.cpow_def_of_ne_zero hbase, ← Complex.ofReal_cpow hy.1.le]
    rw [hfactor, leftWeight, Real.rpow_add hy.1, Real.rpow_natCast]
    push_cast
    ring
  rw [hI, normalizedBetaError, normalizedBetaG, hpow]
  change (betaD t k : ℂ) * (1 + r)⁻¹ *
    (complexBetaLeft t k r / (leftMass t k : ℂ)) - _ = _
  field_simp

/-- The exact remainder as an integrated principal-power derivative under the
left beta density. The integration endpoints are interpreted almost everywhere. -/
theorem normalizedBetaError_eq_integral {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (k : ℕ)
    {r : ℂ} (hr : 0 ≤ r.re) :
    let scale := (t : ℂ) * r
    normalizedBetaError t k r =
      (betaD t k : ℂ) / (1 + r) / (realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) : ℂ) *
        ∫ y : ℝ in 0..1, ((y ^ ((k : ℝ) + t) * (1 - y) ^ (-t) : ℝ) : ℂ) *
          (scale * ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ)) :=
  normalizedBetaError_eq_integral_of_re_or_im ht ht₁ k (.inl hr)

private theorem one_le_norm_one_add {r : ℂ} (hr : 0 ≤ r.re) : 1 ≤ ‖1 + r‖ := by
  simpa only [add_re, one_re] using
    (le_add_of_nonneg_right hr).trans (Complex.re_le_norm (1 + r))

private theorem weight_mul_multiplier_sub (t : ℝ) (k : ℕ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    leftWeight t k y * (1 / y - 1) = y ^ ((k : ℝ) + t - 1) * (1 - y) ^ (1 - t) := by
  have hys : 0 < 1 - y := sub_pos.mpr hy.2
  rw [leftWeight, Real.rpow_sub_one hy.1.ne',
    show 1 - t = -t + 1 by ring, Real.rpow_add_one hys.ne']
  field_simp [hy.1.ne']

private theorem shiftedMass_eq {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    (∫ y : ℝ in 0..1, y ^ ((k : ℝ) + t - 1) * (1 - y) ^ (1 - t)) =
      leftMass t k * ((1 - t) / ((k : ℝ) + t)) := by
  have ha : 0 < (k : ℝ) + t := by positivity
  have hb := sub_pos.mpr ht₁
  let a := (k : ℝ) + t
  let b := 1 - t
  change 0 < a at ha
  change 0 < b at hb
  have hshift : realBetaIntegral a (b + 1) =
      realBetaIntegral (a + 1) b * (b / a) := by
    rw [realBetaIntegral_eq_gamma ha (by positivity : 0 < b + 1),
      realBetaIntegral_eq_gamma (by positivity : 0 < a + 1) hb,
      Real.Gamma_add_one (ne_of_gt (show 0 < b from hb)),
      Real.Gamma_add_one (ne_of_gt (show 0 < a from ha)),
      show a + (b + 1) = a + 1 + b by ring]
    field_simp
  simpa only [a, b, realBetaIntegral, leftMass, add_assoc, add_comm 1 t,
    add_sub_cancel_right] using hshift

private theorem int_multiplier_norm_le {t B : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hB : 0 < B) (hB₁ : B ≤ 1) {r : ℂ}
    (hden : ∀ a : ℝ, 1 ≤ a → B ≤ ‖1 + r * (a : ℂ)‖) {A : ℝ} (hA : 1 ≤ A) :
    ‖∫ a : ℝ in 1..A, (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ)‖ ≤ (1 / B) * (A - 1) := by
  simpa [abs_of_nonneg (sub_nonneg.mpr hA)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := A) (C := 1 / B)
      (f := fun a => (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ)) (fun a ha => by
        rw [uIoc_of_le hA] at ha
        rw [Complex.norm_cpow_real]
        calc
          _ ≤ B ^ (t - 1) := Real.rpow_le_rpow_of_nonpos hB (hden a ha.1.le) (by linarith)
          _ ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB hB₁ (by linarith)
          _ = _ := by rw [Real.rpow_neg_one, one_div]))

/-- A uniform lower bound on the radial denominators controls the kernel error
on the slit plane. -/
theorem norm_normalizedBetaError_le_of_radial_denominator {t B : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) {r : ℂ}
    (hr : 0 ≤ r.re ∨ r.im ≠ 0) (hB : 0 < B) (hB₁ : B ≤ 1)
    (hden : ∀ a : ℝ, 1 ≤ a → B ≤ ‖1 + r * (a : ℂ)‖) :
    ‖normalizedBetaError t k r‖ ≤ ((1 - t) / (k : ℝ)) * (‖r‖ / ‖1 + r‖ / B) := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnorm : 0 < ‖1 + r‖ := hB.trans_le (by simpa using hden 1 le_rfl)
  have hm : 0 < leftMass t k := by
    unfold leftMass
    rw [realBetaIntegral_eq_gamma (by positivity) (sub_pos.mpr ht₁)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (sub_pos.mpr ht₁)))
      (Real.Gamma_pos_of_pos (by linarith))
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ : betaD t k ≤ 1 := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hI :
      ‖∫ y : ℝ in 0..1, (leftWeight t k y : ℂ) *
        ((t : ℂ) * r *
          ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ))‖ ≤
      (t * ‖r‖ / B) * (leftMass t k * ((1 - t) / ((k : ℝ) + t))) := by
    rw [← shiftedMass_eq ht ht₁ k, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with y hy hy'
      have hyI := hy.mpr hy'
      have hA : 1 ≤ 1 / y := (le_div_iff₀ hyI.1).mpr (by simpa using hyI.2.le)
      have hw : 0 ≤ leftWeight t k y :=
        mul_nonneg (Real.rpow_nonneg hyI.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hyI.2.le) _)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hw, Real.norm_of_nonneg ht.le, ← weight_mul_multiplier_sub t k hyI,
        mul_left_comm (leftWeight t k y)]
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (int_multiplier_norm_le ht ht₁ hB hB₁ hden hA) hw)
        (show 0 ≤ t * ‖r‖ by positivity)
      refine h.trans_eq ?_
      ring
    · have h₁ : 0 ≤ (k : ℝ) + t - 1 := by
        have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ((Real.continuous_rpow_const h₁).mul
        ((Real.continuous_rpow_const (sub_nonneg.mpr ht₁.le)).comp
          (continuous_const.sub continuous_id))).const_mul _ |>.intervalIntegrable 0 1
  rw [normalizedBetaError_eq_integral_of_re_or_im ht ht₁ k hr]
  change ‖(betaD t k : ℂ) / (1 + r) / (leftMass t k : ℂ) *
        ∫ y : ℝ in 0..1, (leftWeight t k y : ℂ) *
          ((t : ℂ) * r *
            ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ))‖ ≤ _
  rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg hm.le]
  calc
    _ ≤ betaD t k / ‖1 + r‖ / leftMass t k *
        (t * ‖r‖ / B * (leftMass t k * ((1 - t) / ((k : ℝ) + t)))) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (betaD t k * t * ((1 - t) / ((k : ℝ) + t))) * (‖r‖ / ‖1 + r‖ / B) := by
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 1 * ((1 - t) / ((k : ℝ) + t)) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hd₁ ht.le).trans (by simpa using ht₁.le))
            (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht₁.le) hkR (by linarith)

/-- The smooth-kernel error is bounded by the beta inverse moment times
the normalized radius. Here the degree in the source is (n=k+2). -/
theorem norm_normalizedBetaError_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) :
    let radialFactor := ‖r‖ / ‖1 + r‖
    ‖normalizedBetaError t k r‖ ≤ ((1 - t) / (k : ℝ)) * radialFactor := by
  have h := norm_normalizedBetaError_le_of_radial_denominator ht ht₁ hk (.inl hr)
    zero_lt_one le_rfl (fun a ha => one_le_norm_one_add (by
      simpa [mul_re] using mul_nonneg hr (zero_le_one.trans ha)))
  simpa using h

private theorem radial_norm_error_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : ‖r‖ = 1) {a s : ℝ} (ha : 0 ≤ a) (har : a ≤ r.re)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalizedBetaError t k ((s : ℂ) * r)‖ ≤
      ((1 - t) / (k : ℝ)) * (s - (a / (1 + a)) * s ^ 2) := by
  have hRe : ((s : ℂ) * r).re = s * r.re := by
    simp [Complex.mul_re]
  have hmul : a * s ≤ s * r.re := by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left har hs.1
  have hnorm : 1 + a * s ≤ ‖1 + (s : ℂ) * r‖ := by
    have h := Complex.re_le_norm (1 + (s : ℂ) * r)
    rw [add_re, one_re, hRe] at h
    exact (add_le_add_right hmul 1).trans h
  have hs₀ := hs.1
  have hpos : 0 < 1 + a * s := by positivity
  have h₁ : 0 < 1 + a := by positivity
  have hrad : s / (1 + a * s) ≤ s - (a / (1 + a)) * s ^ 2 := by
    rw [div_le_iff₀ hpos]
    field_simp [h₁.ne']
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg s))
      (sub_nonneg.mpr hs.2)]
  have hRe₀ : 0 ≤ ((s : ℂ) * r).re := by
    rw [hRe]
    exact mul_nonneg hs₀ (ha.trans har)
  have h := norm_normalizedBetaError_le ht ht₁ hk hRe₀
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hr, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (div_le_div_of_nonneg_left hs.1 hpos hnorm).trans hrad

/-- The unweighted, decreasing-weight, and increasing-weight radial integrals of
the remainder have explicit bounds in terms of a lower bound on the real part
of the unit radius. At (a=1/2) their constants are (7/18), (5/36), and (1/4). -/
theorem norm_radial_normalizedBetaError_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : ‖r‖ = 1) {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r.re) :
    let e := (1 - t) / (k : ℝ)
    let b := a / (1 + a)
    let η := fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)
    ‖∫ s : ℝ in 0..1, η s‖ ≤ e * (1 / 2 - b / 3) ∧
    ‖∫ s : ℝ in 0..1, (1 - (s : ℂ)) * η s‖ ≤ e * (1 / 6 - b / 12) ∧
    ‖∫ s : ℝ in 0..1, (s : ℂ) * η s‖ ≤ e * (1 / 3 - b / 4) := by
  dsimp only
  let e := (1 - t) / (k : ℝ)
  let b := a / (1 + a)
  let F : ℝ → ℝ := fun s => e * (s - b * s ^ 2)
  let η := fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)
  have hF : Continuous F := by unfold F; fun_prop
  have h (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s) :
      ‖∫ s : ℝ in 0..1, (w s : ℂ) * η s‖ ≤ ∫ s : ℝ in 0..1, w s * F s := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((hw.mul hF).intervalIntegrable 0 1)
    apply Filter.Eventually.of_forall
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ s hs')]
    exact mul_le_mul_of_nonneg_left (radial_norm_error_le ht ht₁ hk hr ha har hs') (hw₀ s hs')
  have hpow (j : ℕ) : (∫ s : ℝ in 0..1, s ^ j) = (1 : ℝ) / (j + 1) := by
    rw [integral_pow]
    simp
  have h₁ : (∫ s : ℝ in 0..1, F s) = e * (1 / 2 - b / 3) := by
    unfold F
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, ← pow_one (a := fun s : ℝ => s),
      show (fun s : ℝ => s) ^ 1 = (fun s : ℝ => s ^ 1) from rfl, hpow, hpow]
    · ring
    · exact continuous_id.intervalIntegrable _ _
    · exact ((continuous_id.pow 2).const_mul _).intervalIntegrable _ _
  have h₂ : (∫ s : ℝ in 0..1, s * F s) = e * (1 / 3 - b / 4) := by
    simp only [F, show ∀ s : ℝ, s * (e * (s - b * s ^ 2)) =
        e * (s ^ 2 - b * s ^ 3) by intro s; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, hpow, hpow]
    · ring
    · exact (continuous_id.pow 2).intervalIntegrable _ _
    · exact ((continuous_id.pow 3).const_mul _).intervalIntegrable _ _
  have h₃ : (∫ s : ℝ in 0..1, (1 - s) * F s) = e * (1 / 6 - b / 12) := by
    simp only [sub_mul, one_mul]
    have hInt : IntervalIntegrable (fun s : ℝ => s * F s) volume 0 1 :=
      (continuous_id.mul hF).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable 0 1) hInt, h₁, h₂]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ofReal_one, one_mul, h₁] using
      h (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  · simpa only [ofReal_sub, ofReal_one, h₃] using
      h (fun s => 1 - s) (continuous_const.sub continuous_id)
        (fun _ hs => sub_nonneg.mpr hs.2)
  · simpa only [h₂] using h (fun s => s) continuous_id (fun _ hs => hs.1)

private theorem normalizedBetaError_deriv_correction {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    let η := normalizedBetaError t k
    let e := (1 - t) / (k : ℝ)
    ‖(s : ℂ) * deriv η (s : ℂ) + ((1 - t) * s / (1 + s) : ℝ) * η (s : ℂ)‖ ≤
      e * (s / (1 + s)^2) := by
  dsimp only
  let w (y : ℝ) := y ^ k * (1 - y) ^ (-t)
  let v (y : ℝ) := (y : ℂ) + (s : ℂ)
  let J (y : ℝ) := (w y : ℂ) * ((t : ℂ) * v y ^ ((t : ℂ) - 1))
  let F (y : ℝ) := (w y : ℂ) * v y ^ (t : ℂ)
  let Q (y : ℝ) := (w y : ℂ) * (1 - (y : ℂ)) * v y ^ ((t : ℂ) - 1)
  have hslit : (s : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by simpa))
  have hden : 1 + (s : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  have hM : 0 < leftMass t k := by
    unfold leftMass
    rw [realBetaIntegral_eq_gamma (by positivity) (sub_pos.mpr ht₁)]
    positivity
  have hMne : (leftMass t k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
  have hd := hasDerivAt_complexBetaLeft t ht₁ k hslit
  have hP := ((hasDerivAt_id (s : ℂ)).const_add 1).cpow_const
    (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))
    (c := ((t - 1 : ℝ) : ℂ))
  have hG := (((((hasDerivAt_id (s : ℂ)).const_add 1).inv hden).const_mul
      (betaD t k : ℂ)).mul (hd.div_const (leftMass t k : ℂ))).sub
    (hP.const_mul (betaD t k : ℂ))
  have hderiv := hG.deriv
  change deriv (normalizedBetaError t k) (s : ℂ) = _ at hderiv
  have hp : (1 + (s : ℂ)) ^ (((t - 1 : ℝ) : ℂ) - 1) =
      (1 + (s : ℂ)) ^ ((t - 1 : ℝ) : ℂ) / (1 + (s : ℂ)) := by
    rw [cpow_sub _ _ hden, cpow_one]
  have hw : IntervalIntegrable w volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < -t by linarith)).comp_sub_left 1
    have hw' : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-t)) volume 0 1 :=
      by simpa using h.symm
    exact hw'.continuousOn_mul (continuous_id.pow k).continuousOn
  have hv (p : ℂ) : ContinuousOn (fun y => v y ^ p) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro y hy
    exact ((continuousAt_cpow_const (b := p) (mem_slitPlane_iff.mpr
      (.inl (by simpa [v] using add_pos_of_nonneg_of_pos hy.1 hs)))).comp
      (continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  have hwC : IntervalIntegrable (fun y => (w y : ℂ)) volume 0 1 :=
    intervalIntegrable_iff.mpr hw.def'.ofReal
  have hF : IntervalIntegrable F volume 0 1 := hwC.mul_continuousOn (hv _)
  have hJ : IntervalIntegrable J volume 0 1 :=
    hwC.mul_continuousOn (continuousOn_const.mul (hv _))
  have hInt : (1 + (s : ℂ)) * (∫ y in (0 : ℝ)..1, J y) -
      (t : ℂ) * (∫ y in (0 : ℝ)..1, F y) = (t : ℂ) * ∫ y in (0 : ℝ)..1, Q y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hJ.const_mul _) (hF.const_mul _),
      ← intervalIntegral.integral_const_mul]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hvne : v y ≠ 0 := by
      simpa only [v, ofReal_add] using ofReal_ne_zero.mpr (add_pos hy.1 hs).ne'
    have hpw : v y ^ (t : ℂ) = v y * v y ^ ((t : ℂ) - 1) := by
      rw [cpow_sub _ _ hvne, cpow_one]
      field_simp
    simp only [J, F, Q, hpw, v]
    ring
  have hEq :
      (s : ℂ) * deriv (normalizedBetaError t k) (s : ℂ) +
        (((1 - t) * s / (1 + s) : ℝ) : ℂ) * normalizedBetaError t k (s : ℂ) =
      ((betaD t k : ℂ) * (t : ℂ) * (s : ℂ) / (1 + (s : ℂ))^2 /
        (leftMass t k : ℂ)) * ∫ y in (0 : ℝ)..1, Q y := by
    change deriv (normalizedBetaError t k) (s : ℂ) =
      (betaD t k : ℂ) * (-1 / (1 + (s : ℂ)) ^ 2) * ((∫ y in (0 : ℝ)..1, F y) / (leftMass t k : ℂ)) +
        (betaD t k : ℂ) * (1 + (s : ℂ))⁻¹ * ((∫ y in (0 : ℝ)..1, J y) / (leftMass t k : ℂ)) -
        (betaD t k : ℂ) * (((t - 1 : ℝ) : ℂ) * (1 + (s : ℂ)) ^ (((t - 1 : ℝ) : ℂ) - 1) * 1) at hderiv
    rw [hderiv, hp, normalizedBetaError, normalizedBetaG]
    change _ + _ * ((betaD t k : ℂ) * (1 + (s : ℂ))⁻¹ *
      ((∫ y in (0 : ℝ)..1, F y) / (leftMass t k : ℂ)) - _) = _
    push_cast
    calc
      _ = ((betaD t k : ℂ) * (s : ℂ) / (1 + (s : ℂ))^2 / (leftMass t k : ℂ)) *
          ((1 + (s : ℂ)) * (∫ y in (0 : ℝ)..1, J y) - (t : ℂ) * (∫ y in (0 : ℝ)..1, F y)) := by
        field_simp [hden, hMne]
        ring
      _ = _ := by rw [hInt]; ring
  have hQ : ‖∫ y in (0 : ℝ)..1, Q y‖ ≤ leftMass t k * ((1 - t) / ((k : ℝ) + t)) := by
    rw [← shiftedMass_eq ht ht₁ k]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with y hy hy'
      have hyI := hy.mpr hy'
      have hys : 0 < 1 - y := sub_pos.mpr hyI.2
      have hw₀ : 0 ≤ w y := mul_nonneg (pow_nonneg hyI.1.le _) (Real.rpow_nonneg hys.le _)
      have hbase : ‖v y‖ = y + s := by
        unfold v
        rw [← ofReal_add, norm_real, Real.norm_of_nonneg (by linarith [hyI.1])]
      have hpow : (y + s) ^ (t - 1) ≤ y ^ (t - 1) :=
        Real.rpow_le_rpow_of_nonpos hyI.1 (by linarith) (sub_nonpos.mpr ht₁.le)
      unfold Q
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hw₀,
        ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg hys.le, ← ofReal_sub,
        norm_cpow_real, hbase]
      refine (mul_le_mul_of_nonneg_left hpow (mul_nonneg hw₀ hys.le)).trans_eq ?_
      unfold w
      rw [show (k : ℝ) + t - 1 = (k : ℝ) + (t - 1) by ring,
        Real.rpow_add hyI.1, Real.rpow_natCast,
        show 1 - t = -t + 1 by ring, Real.rpow_add_one hys.ne']
      ring
    · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact ((Real.continuous_rpow_const (show 0 ≤ (k : ℝ) + t - 1 by linarith)).mul
        ((Real.continuous_rpow_const (sub_nonneg.mpr ht₁.le)).comp
          (continuous_const.sub continuous_id))).intervalIntegrable 0 1
  rw [hEq, norm_mul]
  refine (mul_le_mul_of_nonneg_left hQ (norm_nonneg _)).trans ?_
  have hd₀ : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio : (1 - t) / ((k : ℝ) + t) ≤ (1 - t) / (k : ℝ) :=
    div_le_div_of_nonneg_left (by linarith) hkR (by linarith)
  have hdt : betaD t k * t ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hd₁ ht.le]
  rw [← ofReal_one, ← ofReal_add, ← ofReal_pow, ← ofReal_mul, ← ofReal_mul,
    ← ofReal_div, ← ofReal_div, norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ = (betaD t k * t) * ((1 - t) / ((k : ℝ) + t)) * (s / (1 + s)^2) := by
      field_simp
    _ ≤ _ := by
      gcongr
      exact (mul_le_of_le_one_left (by positivity) hdt).trans hratio

/-- Positive real radii give bounds for the error derivative and the derivative
of the radius times the error. The factor (s) converts to angular speed. -/
theorem norm_normalizedBetaError_radial_deriv_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    let η := normalizedBetaError t k
    let e := (1 - t) / (k : ℝ)
    ‖(s : ℂ) * deriv η (s : ℂ)‖ ≤ e * (s / (1 + s)) ∧
    ‖η (s : ℂ) + (s : ℂ) * deriv η (s : ℂ)‖ ≤
      e * (s / (1 + s) + s / (1 + s)^2) := by
  dsimp only
  let η := normalizedBetaError t k (s : ℂ)
  let D := (s : ℂ) * deriv (normalizedBetaError t k) (s : ℂ)
  let b := (1 - t) * s / (1 + s)
  let e := (1 - t) / (k : ℝ)
  have hη : ‖η‖ ≤ e * (s / (1 + s)) := by
    have h := norm_normalizedBetaError_le ht ht₁ hk (show 0 ≤ (s : ℂ).re by simpa using hs.le)
    simpa [η, e, ← ofReal_add, ← ofReal_one, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg (show 0 ≤ 1 + s by positivity)] using h
  have hC : ‖D + (b : ℂ) * η‖ ≤ e * (s / (1 + s)^2) :=
    normalizedBetaError_deriv_correction ht ht₁ hk hs
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ s / (1 + s) := by
    unfold b
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (by linarith : 1 - t ≤ 1) hs.le).trans_eq (one_mul s)
  have hb₁ : b ≤ 1 := hb'.trans ((div_le_one (by positivity)).mpr (by linarith))
  have hsame : s / (1 + s)^2 + (s / (1 + s)) * (s / (1 + s)) = s / (1 + s) := by
    field_simp
  constructor
  · change ‖D‖ ≤ _
    calc
      ‖D‖ = ‖(D + (b : ℂ) * η) - (b : ℂ) * η‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖D + (b : ℂ) * η‖ + ‖(b : ℂ) * η‖ := norm_sub_le _ _
      _ ≤ e * (s / (1 + s)^2) + (s / (1 + s)) * (e * (s / (1 + s))) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hb]
        exact add_le_add hC (mul_le_mul hb' hη (norm_nonneg _) (by positivity))
      _ = _ := by linear_combination e * hsame
  · change ‖η + D‖ ≤ _
    calc
      ‖η + D‖ = ‖(D + (b : ℂ) * η) + ((1 - b : ℝ) : ℂ) * η‖ := by
        push_cast
        ring_nf
      _ ≤ ‖D + (b : ℂ) * η‖ + ‖((1 - b : ℝ) : ℂ) * η‖ := norm_add_le _ _
      _ ≤ e * (s / (1 + s)^2) + e * (s / (1 + s)) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hb₁)]
        exact add_le_add hC ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hη)
      _ = _ := by ring

/-- A lower bound on the radial denominator controls the smooth kernel on the slit plane. -/
theorem norm_normalizedBetaG_le_of_denominator {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {r : ℂ} (hr : r ∈ slitPlane) {B : ℝ}
    (hB : 0 < B) (hB₁ : B ≤ 1) (hden : B ≤ ‖1 + r‖) :
    ‖normalizedBetaG t k r‖ ≤ 1 / B + (1 - t) / (k : ℝ) * (‖r‖ / B ^ 2) := by
  let D := ‖1 + r‖
  let M := leftMass t k
  have hD : 0 < D := hB.trans_le hden
  have hM : 0 < M := by
    unfold M leftMass
    rw [realBetaIntegral_eq_gamma (by positivity) (by linarith)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by positivity))
  let W (y : ℝ) := y ^ ((k : ℝ) + t - 1) * (1 - y) ^ (1 - t)
  have hWi : IntervalIntegrable W volume 0 1 := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ (k : ℝ) + t - 1)).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - t)).comp
        (continuous_const.sub continuous_id))).intervalIntegrable 0 1
  have hI : ‖∫ y : ℝ in 0..1, (leftWeight t k y : ℂ) * (1 + r / (y : ℂ)) ^ (t : ℂ)‖ ≤
      D ^ t * M + (D ^ t * (‖r‖ / D)) * (M * ((1 - t) / ((k : ℝ) + t))) := by
    rw [← shiftedMass_eq ht ht₁, ← show (∫ y : ℝ in 0..1, leftWeight t k y) = M from
      leftWeight_mass t k, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((leftWeight_intervalIntegrable ht ht₁ k).const_mul _) (hWi.const_mul _)]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      (((leftWeight_intervalIntegrable ht ht₁ k).const_mul _).add (hWi.const_mul _))
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with y hy hy'
    have hyI := hy.mpr hy'
    let b := 1 / y - 1
    have hb : 0 ≤ b := sub_nonneg.mpr ((le_div_iff₀ hyI.1).mpr (by simpa using hyI.2.le))
    have hw₀ : 0 ≤ leftWeight t k y :=
      mul_nonneg (Real.rpow_nonneg hyI.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hyI.2.le) _)
    have hdif : ‖1 + r / (y : ℂ)‖ ≤ D * (1 + (‖r‖ / D) * b) := by
      have heq : 1 + r / (y : ℂ) = (1 + r) + r * (b : ℂ) := by unfold b; push_cast; ring
      rw [heq]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg hb]
      change D + ‖r‖ * b = _
      field_simp
    have hp : ‖1 + r / (y : ℂ)‖ ^ t ≤ D ^ t * (1 + (‖r‖ / D) * b) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hdif ht.le).trans ?_
      rw [Real.mul_rpow hD.le (by positivity)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (by positivity : 0 ≤ (‖r‖ / D) * b)) ht₁.le
    rw [norm_mul, norm_real, Real.norm_of_nonneg hw₀, norm_cpow_real]
    change _ ≤ D ^ t * leftWeight t k y + (D ^ t * (‖r‖ / D)) * W y
    rw [show W y = leftWeight t k y * b from (weight_mul_multiplier_sub t k hyI).symm]
    exact (mul_le_mul_of_nonneg_left hp hw₀).trans_eq (by ring)
  rw [normalizedBetaG_eq_principal t k hr]
  change ‖(betaD t k : ℂ) * (1 + r)⁻¹ *
    ((∫ y : ℝ in 0..1, (leftWeight t k y : ℂ) * (1 + r / (y : ℂ)) ^ (t : ℂ)) / (M : ℂ))‖ ≤ _
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  rw [norm_mul, norm_mul, norm_inv, norm_div, norm_real, norm_real,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg hM.le]
  have hDp : D ^ t / D ≤ 1 / B := by
    rw [← Real.rpow_sub_one hD.ne']
    calc
      _ ≤ B ^ (t - 1) := Real.rpow_le_rpow_of_nonpos hB hden (by linarith)
      _ ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB hB₁ (by linarith)
      _ = _ := by rw [Real.rpow_neg_one, one_div]
  have hR : ‖r‖ / D ≤ ‖r‖ / B := div_le_div_of_nonneg_left (norm_nonneg _) hB hden
  have hE : (1 - t) / ((k : ℝ) + t) ≤ (1 - t) / (k : ℝ) :=
    div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hk) (by linarith)
  calc
    _ ≤ 1 * D⁻¹ * ((D ^ t * M + (D ^ t * (‖r‖ / D)) *
        (M * ((1 - t) / ((k : ℝ) + t)))) / M) := by gcongr
    _ = D ^ t / D + (D ^ t / D) * (‖r‖ / D) * ((1 - t) / ((k : ℝ) + t)) := by
      field_simp
    _ ≤ 1 / B + (1 / B) * (‖r‖ / B) * ((1 - t) / (k : ℝ)) := by gcongr
    _ = _ := by ring


end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
