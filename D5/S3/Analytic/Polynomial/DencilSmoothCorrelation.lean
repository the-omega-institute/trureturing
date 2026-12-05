/- GID: D5/S3/Analytic/Polynomial/DencilSmoothCorrelation
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilSmoothCorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact smooth correlation error and bounds on the two right-half-plane arcs. -/

module

public import D5.S3.Analytic.Polynomial.DencilKernelError
public import D5.S3.Analytic.Polynomial.DencilLimitingCorrelation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The smooth correlation error

The difference between the smooth correlation of Section 20.1 of
<https://arxiv.org/html/2612.04540v1#S20.SS1> and the scaled limiting
correlation is controlled by three weighted moments of the beta remainder.
-/

open Set MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- Integration of a kernel along the radius, with an additional weight. -/
def betaRadialMoment (f : ℂ → ℂ) (r : ℂ) (w : ℝ → ℂ) : ℂ :=
  ∫ s : ℝ in 0..1, w s * f ((s : ℂ) * r)

/-- The principal limiting profile along a radius. -/
def limitingBetaG (t : ℝ) (r : ℂ) : ℂ :=
  (1 + r) ^ ((t - 1 : ℝ) : ℂ)

/-- The smooth term `C` in the normalized beta correlation. -/
def normalizedBetaSmoothCorrelation (t : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  let r := exp (-(u : ℂ) * I)
  let y := normalizedBetaGRadial t k r (fun _ => 1)
  let b := normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))
  Neg.neg (y - b + (t : ℂ) * y * conj b).im / Real.sin u

private theorem radial_re_nonneg {r : ℂ} (hr : 0 ≤ r.re) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ((s : ℂ) * r).re := by
  simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_nonneg hs hr

private theorem radial_one_add_mem_slit {r : ℂ} (hr : 0 ≤ r.re) {s : ℝ} (hs : 0 ≤ s) :
    1 + (s : ℂ) * r ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by
  simp only [add_re, one_re]
  linarith [radial_re_nonneg hr hs]))

private theorem continuousOn_limitingBetaG {r : ℂ} (hr : 0 ≤ r.re) (t : ℝ) :
    ContinuousOn (fun s : ℝ => limitingBetaG t ((s : ℂ) * r)) (Icc 0 1) := by
  intro s hs
  have hBase : Continuous (fun a : ℝ => 1 + (a : ℂ) * r) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  exact ((continuousAt_cpow_const (radial_one_add_mem_slit hr hs.1)).comp_of_eq
    (hBase.continuousAt (x := s)) rfl).continuousWithinAt

private theorem norm_limitingBetaG_le_one {r : ℂ} (hr : 0 ≤ r.re) {t : ℝ} (ht₁ : t < 1) :
    ‖limitingBetaG t r‖ ≤ 1 := by
  have h : 1 ≤ ‖1 + r‖ := by
    simpa only [add_re, one_re] using
      (le_add_of_nonneg_right hr).trans (Complex.re_le_norm (1 + r))
  unfold limitingBetaG
  rw [norm_cpow_real]
  exact (Real.rpow_le_rpow_of_exponent_le h (sub_nonpos.mpr ht₁.le)).trans_eq (Real.rpow_zero _)

private theorem radial_error_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) (hr₀ : r ≠ 0) :
    IntervalIntegrable (fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrableOn_const (C := ((1 - t) / (k : ℝ)) * ‖r‖) (by simp)).mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    refine ContinuousOn.sub ?_ ?_
    · intro s hs
      have hsr : (s : ℂ) * r ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        have hre := radial_re_nonneg hr hs.1.le
        by_cases h : 0 < ((s : ℂ) * r).re
        · exact Or.inl h
        · right
          intro hi
          apply mul_ne_zero (ofReal_ne_zero.mpr hs.1.ne') hr₀
          exact Complex.ext (by simp [le_antisymm (not_lt.mp h) hre]) (by simpa using hi)
      have hG : ContinuousAt (normalizedBetaG t k) ((s : ℂ) * r) := by
        unfold normalizedBetaG
        have hInv : ContinuousAt (fun z : ℂ => (1 + z)⁻¹) ((s : ℂ) * r) :=
          (continuousAt_const.add continuousAt_id).inv₀
            (slitPlane_ne_zero (radial_one_add_mem_slit hr hs.1.le))
        exact (continuousAt_const.mul hInv).mul
          ((hasDerivAt_complexBetaLeft t ht₁ k hsr).continuousAt.div_const _)
      have hScale : Continuous (fun a : ℝ => (a : ℂ) * r) :=
        continuous_ofReal.mul continuous_const
      exact (hG.comp_of_eq (hScale.continuousAt (x := s)) rfl).continuousWithinAt
    · exact continuousOn_const.mul ((continuousOn_limitingBetaG hr t).mono Ioo_subset_Icc_self)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    have hsre := radial_re_nonneg hr hs.1.le
    have hden : 1 ≤ ‖1 + (s : ℂ) * r‖ :=
      (Complex.re_le_norm _).trans' (by simp only [add_re, one_re]; linarith)
    have hrad : ‖(s : ℂ) * r‖ ≤ ‖r‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    exact (norm_normalizedBetaError_le ht ht₁ hk hsre).trans
      (mul_le_mul_of_nonneg_left ((div_le_self (norm_nonneg _) hden).trans hrad)
        (div_nonneg (sub_nonneg.mpr ht₁.le) (Nat.cast_nonneg k)))

private theorem radial_moment_error {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) (hr₀ : r ≠ 0)
    {w : ℝ → ℂ} (hw : Continuous w) :
    betaRadialMoment (normalizedBetaG t k) r w =
      (betaD t k : ℂ) * betaRadialMoment (limitingBetaG t) r w +
      betaRadialMoment (normalizedBetaError t k) r w := by
  have hL : IntervalIntegrable (fun s => w s * limitingBetaG t ((s : ℂ) * r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hw.continuousOn.mul (continuousOn_limitingBetaG hr t)
  have hE := (radial_error_integrable ht ht₁ hk hr hr₀).continuousOn_mul hw.continuousOn
  unfold betaRadialMoment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hL.const_mul _) hE]
  congr 1
  funext s
  unfold normalizedBetaError limitingBetaG
  ring

private theorem radial_moment_sub {f : ℂ → ℂ} {r : ℂ}
    (h : IntervalIntegrable (fun s : ℝ => f ((s : ℂ) * r)) volume 0 1)
    (hw : IntervalIntegrable (fun s : ℝ => (1 - (s : ℂ)) * f ((s : ℂ) * r)) volume 0 1) :
    betaRadialMoment f r (fun _ => 1) - betaRadialMoment f r (fun s => 1 - (s : ℂ)) =
      betaRadialMoment f r (fun s => (s : ℂ)) := by
  unfold betaRadialMoment
  simp only [one_mul]
  rw [← intervalIntegral.integral_sub h hw]
  congr 1
  funext s
  ring

private theorem radial_g_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) (hr₀ : r ≠ 0) :
    IntervalIntegrable (fun s : ℝ => normalizedBetaG t k ((s : ℂ) * r)) volume 0 1 := by
  have h : IntervalIntegrable (fun s : ℝ => limitingBetaG t ((s : ℂ) * r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_limitingBetaG hr t
  convert (h.const_mul (betaD t k : ℂ)).add (radial_error_integrable ht ht₁ hk hr hr₀) using 1
  ext s
  simp only [normalizedBetaError, limitingBetaG]
  ring

private theorem smooth_numerator_decomposition {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) (hrUnit : ‖r‖ = 1) :
    let M := fun f w => betaRadialMoment f r w
    let J := fun f => M f (fun _ => 1)
    let W := fun f => M f (fun s => 1 - (s : ℂ))
    let T := fun f => M f (fun s => (s : ℂ))
    let g := normalizedBetaG t k
    let L := limitingBetaG t
    let η := normalizedBetaError t k
    let d : ℂ := betaD t k
    r * J g - r * W g + (t : ℂ) * (r * J g) * conj (r * W g) -
        d * (r * T L + (t : ℂ) * J L * conj (W L)) =
      r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
        (t : ℂ) * d * (d - 1) * (J L * conj (W L)) := by
  dsimp only
  have hr₀ : r ≠ 0 := fun h => by simp [h] at hrUnit
  have hG := radial_g_integrable ht ht₁ hk hr hr₀
  have hGW := hG.continuousOn_mul
    (continuous_const.sub continuous_ofReal : Continuous fun s : ℝ => 1 - (s : ℂ)).continuousOn
  have hUnit : r * conj r = 1 := by rw [mul_conj, normSq_eq_norm_sq, hrUnit]; norm_num
  rw [← mul_sub, radial_moment_sub hG hGW, map_mul]
  rw [show (t : ℂ) * (r * betaRadialMoment (normalizedBetaG t k) r (fun _ => 1)) *
      (conj r * conj (betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)))) =
    (r * conj r) * ((t : ℂ) * betaRadialMoment (normalizedBetaG t k) r (fun _ => 1) *
      conj (betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)))) by ring,
    hUnit, one_mul]
  have hI := radial_moment_error ht ht₁ hk hr hr₀ (continuous_const (y := (1 : ℂ)))
  have hW : betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)) =
      (betaD t k : ℂ) * betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ)) +
      betaRadialMoment (normalizedBetaError t k) r (fun s => 1 - (s : ℂ)) :=
    radial_moment_error ht ht₁ hk hr hr₀ (continuous_const.sub continuous_ofReal)
  have hT := radial_moment_error ht ht₁ hk hr hr₀ continuous_ofReal
  generalize h : betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)) = W at hW ⊢
  rw [hT, hI, hW]
  simp only [map_add, map_mul, conj_ofReal]
  ring

private theorem radial_cpow_hasDerivAt {r : ℂ} (hr : 0 ≤ r.re) (p : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun a : ℝ => (1 + (a : ℂ) * r) ^ (p : ℂ))
      ((p : ℂ) * r * limitingBetaG p ((s : ℂ) * r)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).mul_const r).const_add 1
  simpa only [limitingBetaG, id_eq, one_mul, ofReal_sub, ofReal_one,
    mul_assoc, mul_comm, mul_left_comm] using
    (h.cpow_const (c := (p : ℂ)) (radial_one_add_mem_slit hr hs)).comp_ofReal

private theorem radial_cpow_primitive {r : ℂ} (hr : 0 ≤ r.re) (p : ℝ) :
    (p : ℂ) * r * betaRadialMoment (limitingBetaG p) r (fun _ => 1) =
      (1 + r) ^ (p : ℂ) - 1 := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) := radial_cpow_hasDerivAt hr p
    (show 0 ≤ s from ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hs).1)
  have hc := (continuousOn_limitingBetaG hr p).const_mul ((p : ℂ) * r)
  rw [← uIcc_of_le zero_le_one] at hc
  simpa only [betaRadialMoment, one_mul, intervalIntegral.integral_const_mul, ofReal_zero,
    ofReal_one, zero_mul, add_zero, one_cpow] using
    integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

private theorem radial_limiting_weighted_primitive {r : ℂ} (hr : 0 ≤ r.re) (t : ℝ) :
    ((1 + t : ℝ) : ℂ) * r *
      (1 + (t : ℂ) * (r * betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ)))) =
      (1 + r) ^ ((1 + t : ℝ) : ℂ) - 1 := by
  let F : ℝ → ℂ := fun s => (1 + (s : ℂ) * r) ^ (t : ℂ)
  let L : ℝ → ℂ := fun s => limitingBetaG t ((s : ℂ) * r)
  have hF : ContinuousOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    exact (radial_cpow_hasDerivAt hr t hs.1).continuousAt.continuousWithinAt
  have hL : ContinuousOn L (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_limitingBetaG hr t
  have hW : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (fun a : ℝ => (1 - (a : ℂ)) * F a)
        ((t : ℂ) * r * ((1 - (s : ℂ)) * L s) - F s) s := by
    have hs₀ : 0 ≤ s := ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hs).1
    convert (((hasDerivAt_id (s : ℂ)).comp_ofReal).const_sub 1).mul
      (radial_cpow_hasDerivAt hr t hs₀) using 1
    · rfl
    · change _ = (-1 : ℂ) * F s + (1 - (s : ℂ)) * ((t : ℂ) * r * L s)
      ring
  have hWL : IntervalIntegrable (fun s => (1 - (s : ℂ)) * L s) volume 0 1 :=
    (hW.continuousOn.mul hL).intervalIntegrable
  have h := integral_eq_sub_of_hasDerivAt hd ((hWL.const_mul ((t : ℂ) * r)).sub hF.intervalIntegrable)
  rw [intervalIntegral.integral_sub (hWL.const_mul ((t : ℂ) * r)) hF.intervalIntegrable,
    intervalIntegral.integral_const_mul] at h
  simp only [F, ofReal_zero, ofReal_one, sub_self, zero_mul, add_zero, one_cpow,
    sub_zero, one_mul, zero_sub] at h
  have hInt : (∫ s : ℝ in 0..1, F s) =
      betaRadialMoment (limitingBetaG (1 + t)) r (fun _ => 1) := by
    simp only [F, betaRadialMoment, one_mul, limitingBetaG, add_sub_cancel_left]
  have hW' : 1 + (t : ℂ) * (r * betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ))) =
      ∫ s : ℝ in 0..1, F s := by
    change (t : ℂ) * r * betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ)) -
      (∫ s : ℝ in 0..1, F s) = -1 at h
    linear_combination h
  rw [hW', hInt, radial_cpow_primitive hr]

private theorem smooth_radial_limiting_eq_integral {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : 0 ≤ Real.cos u) :
    let r := exp (-(u : ℂ) * I)
    let L := limitingBetaG t
    let J := betaRadialMoment L r (fun _ => 1)
    let W := betaRadialMoment L r (fun s => 1 - (s : ℂ))
    let T := betaRadialMoment L r (fun s => (s : ℂ))
    Neg.neg (r * T + (t : ℂ) * J * conj W).im / Real.sin u =
      limitingCorrelationIntegral t (-Real.cos u) := by
  dsimp only
  let r := exp (-(u : ℂ) * I)
  let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
  let W := betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ))
  let T := betaRadialMoment (limitingBetaG t) r (fun s => (s : ℂ))
  have hre : r.re = Real.cos u := by
    dsimp only [r]
    rw [← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hUnit : r * conj r = 1 := by
    dsimp only [r]
    rw [mul_conj, normSq_eq_norm_sq, ← ofReal_neg, norm_exp_ofReal_mul_I]
    norm_num
  have hDiff : J - W = T := by
    have hc := continuousOn_limitingBetaG (hre ▸ hcos : 0 ≤ r.re) t
    rw [← uIcc_of_le zero_le_one] at hc
    exact radial_moment_sub hc.intervalIntegrable
      ((continuous_const.sub continuous_ofReal).continuousOn.mul hc).intervalIntegrable
  have hI : 1 + (t : ℂ) * (r * J) = (1 + r) ^ (t : ℂ) := by
    have h := radial_cpow_primitive (hre ▸ hcos : 0 ≤ r.re) t
    change (t : ℂ) * r * J = (1 + r) ^ (t : ℂ) - 1 at h
    linear_combination h
  have hW := radial_limiting_weighted_primitive (hre ▸ hcos : 0 ≤ r.re) t
  have hz : exp (((Real.pi - u : ℝ) : ℂ) * I) = -r := by
    rw [ofReal_sub, sub_mul, sub_eq_add_neg, exp_add, exp_pi_mul_I, ← neg_mul, neg_one_mul]
  rw [← Real.cos_pi_sub, ← analyticLimitingCorrelation_eq_integral t ht ht₁
    (θ := Real.pi - u) (by simpa only [Real.sin_pi_sub] using hsin.ne')]
  unfold analyticLimitingCorrelation
  dsimp only
  rw [Real.sin_pi_sub, hz, sub_neg_eq_add, ← hI, ← hW]
  change _ = -((-r * (-(↑(1 + t) : ℂ) * (1 + (t : ℂ) * (r * J)))) *
    conj ((↑(1 + t) : ℂ) * r * (1 + (t : ℂ) * (r * W)))).im /
      ((t * (1 + t) ^ 2) * Real.sin u)
  have hProduct :
      (-r * (-(↑(1 + t) : ℂ) * (1 + (t : ℂ) * (r * J)))) *
        conj ((↑(1 + t) : ℂ) * r * (1 + (t : ℂ) * (r * W))) =
      (((1 + t) ^ 2 : ℝ) : ℂ) *
        (1 + (t : ℂ) * (r * J) + (t : ℂ) * conj (r * W) +
          (t : ℂ) ^ 2 * J * conj W) := by
    simp only [map_mul, map_add, map_one, conj_ofReal, ofReal_pow]
    calc
      _ = (↑(1 + t) : ℂ) ^ 2 * (r * conj r) *
          (1 + (t : ℂ) * (r * J) + (t : ℂ) * (conj r * conj W) +
            (t : ℂ) ^ 2 * (r * conj r) * J * conj W) := by ring
      _ = _ := by rw [hUnit]; ring
  rw [hProduct, im_ofReal_mul]
  have hIm :
      (1 + (t : ℂ) * (r * J) + (t : ℂ) * conj (r * W) +
          (t : ℂ) ^ 2 * J * conj W).im =
        t * (r * T + (t : ℂ) * J * conj W).im := by
    rw [show (t : ℂ) ^ 2 * J * conj W = (↑(t ^ 2) : ℂ) * (J * conj W) by push_cast; ring,
      ← hDiff, mul_sub, mul_assoc (t : ℂ) J (conj W)]
    simp only [add_im, one_im, zero_add, im_ofReal_mul, conj_im, sub_im]
    ring
  rw [hIm]
  change Neg.neg (r * T + (t : ℂ) * J * conj W).im / Real.sin u = _
  have htAdd : 1 + t ≠ 0 := by positivity
  field_simp [ht.ne', htAdd, hsin.ne']

/-- The smooth error splits into the first radial moment of the kernel error, two
product differences, and the normalization correction. The limiting term is the
same beta integral that gives the limiting secant bounds. -/
theorem normalizedBetaSmoothCorrelation_sub_limiting_eq {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hu : 0 < u) (huπ : u < Real.pi) (hcos : 0 ≤ Real.cos u) :
    let r := exp (-(u : ℂ) * I)
    let M := fun f w => betaRadialMoment f r w
    let J := fun f => M f (fun _ => 1)
    let W := fun f => M f (fun s => 1 - (s : ℂ))
    let T := fun f => M f (fun s => (s : ℂ))
    let g := normalizedBetaG t k
    let L := limitingBetaG t
    let η := normalizedBetaError t k
    let d : ℂ := betaD t k
    normalizedBetaSmoothCorrelation t k u -
        betaD t k * limitingCorrelationIntegral t (-Real.cos u) =
      Neg.neg (r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
        (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u := by
  dsimp only
  have hre : (exp (-(u : ℂ) * I)).re = Real.cos u := by
    rw [← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]
  have hUnit : ‖exp (-(u : ℂ) * I)‖ = 1 := by rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have h := smooth_numerator_decomposition ht ht₁ hk (hre ▸ hcos) hUnit
  dsimp only at h
  rw [← smooth_radial_limiting_eq_integral ht ht₁ hu huπ hcos,
    normalizedBetaSmoothCorrelation, ← h]
  simp only [sub_im, im_ofReal_mul]
  unfold normalizedBetaGRadial betaRadialMoment
  ring

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
