/- GID: D5/S3/Analytic/Polynomial/DencilSmoothCorrelation
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilSmoothCorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact smooth correlation error and bounds on the two right-half-plane arcs. -/

module

public import D5.S3.Analytic.Polynomial.DencilKernelError
public import D5.S3.Analytic.Polynomial.DencilLimitingCorrelation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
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

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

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

private theorem radial_one_add_mem_slit {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) : 1 + (s : ℂ) * r ∈ slitPlane := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  refine mem_slitPlane_iff.mpr (hr.imp (fun hre => ?_) (fun him => ?_))
  · simp only [add_re, one_re]
    linarith [radial_re_nonneg hre hs]
  · simpa [mul_im] using mul_ne_zero h.ne' him

private theorem continuousOn_limitingBetaG {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) (t : ℝ) :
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

private theorem radial_error_integrable_of_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) (hr₀ : r ≠ 0)
    {B : ℝ} (hB : ∀ s ∈ Ioo (0 : ℝ) 1, ‖normalizedBetaError t k ((s : ℂ) * r)‖ ≤ B) :
    IntervalIntegrable (fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrableOn_const (C := B) (by simp)).mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    refine ContinuousOn.sub ?_ ?_
    · intro s hs
      have hsr : (s : ℂ) * r ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        rcases hr with hre | him
        · have hre' := radial_re_nonneg hre hs.1.le
          by_cases h : 0 < ((s : ℂ) * r).re
          · exact Or.inl h
          · right
            intro hi
            apply mul_ne_zero (ofReal_ne_zero.mpr hs.1.ne') hr₀
            exact Complex.ext (by simp [le_antisymm (not_lt.mp h) hre']) (by simpa using hi)
        · exact .inr (by simpa [mul_im] using mul_ne_zero hs.1.ne' him)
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
    exact hB s hs

private theorem radial_error_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) (hr₀ : r ≠ 0) :
    IntervalIntegrable (fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)) volume 0 1 := by
  apply radial_error_integrable_of_bound ht ht₁ (.inl hr) hr₀
    (B := ((1 - t) / (k : ℝ)) * ‖r‖)
  intro s hs
  have hsre := radial_re_nonneg hr hs.1.le
  have hden : 1 ≤ ‖1 + (s : ℂ) * r‖ :=
    (Complex.re_le_norm _).trans' (by simp only [add_re, one_re]; linarith)
  have hrad : ‖(s : ℂ) * r‖ ≤ ‖r‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
  exact (norm_normalizedBetaError_le ht ht₁ hk hsre).trans
    (mul_le_mul_of_nonneg_left ((div_le_self (norm_nonneg _) hden).trans hrad)
      (div_nonneg (sub_nonneg.mpr ht₁.le) (Nat.cast_nonneg k)))

private theorem radial_moment_error_of_integrable {t : ℝ} {k : ℕ}
    {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0)
    (hE : IntervalIntegrable (fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)) volume 0 1)
    {w : ℝ → ℂ} (hw : Continuous w) :
    betaRadialMoment (normalizedBetaG t k) r w =
      (betaD t k : ℂ) * betaRadialMoment (limitingBetaG t) r w +
      betaRadialMoment (normalizedBetaError t k) r w := by
  have hL : IntervalIntegrable (fun s => w s * limitingBetaG t ((s : ℂ) * r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hw.continuousOn.mul (continuousOn_limitingBetaG hr t)
  have hwE := hE.continuousOn_mul hw.continuousOn
  unfold betaRadialMoment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hL.const_mul _) hwE]
  congr 1
  funext s
  unfold normalizedBetaError limitingBetaG
  ring

private theorem radial_moment_error {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ}
    (hk : 0 < k) {r : ℂ} (hr : 0 ≤ r.re) (hr₀ : r ≠ 0)
    {w : ℝ → ℂ} (hw : Continuous w) :
    betaRadialMoment (normalizedBetaG t k) r w =
      (betaD t k : ℂ) * betaRadialMoment (limitingBetaG t) r w +
      betaRadialMoment (normalizedBetaError t k) r w :=
  radial_moment_error_of_integrable (.inl hr) (radial_error_integrable ht ht₁ hk hr hr₀) hw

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

private theorem radial_g_integrable {t : ℝ} {k : ℕ}
    {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0)
    (hE : IntervalIntegrable (fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)) volume 0 1) :
    IntervalIntegrable (fun s : ℝ => normalizedBetaG t k ((s : ℂ) * r)) volume 0 1 := by
  have h : IntervalIntegrable (fun s : ℝ => limitingBetaG t ((s : ℂ) * r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_limitingBetaG hr t
  convert (h.const_mul (betaD t k : ℂ)).add hE using 1
  ext s
  simp only [normalizedBetaError, limitingBetaG]
  ring

private theorem smooth_numerator_decomposition {t : ℝ} {k : ℕ}
    {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) (hrUnit : ‖r‖ = 1)
    (hE : IntervalIntegrable (fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)) volume 0 1) :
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
  have hG := radial_g_integrable hr hE
  have hGW := hG.continuousOn_mul
    (continuous_const.sub continuous_ofReal : Continuous fun s : ℝ => 1 - (s : ℂ)).continuousOn
  have hUnit : r * conj r = 1 := by rw [mul_conj, normSq_eq_norm_sq, hrUnit]; norm_num
  rw [← mul_sub, radial_moment_sub hG hGW, map_mul]
  rw [show (t : ℂ) * (r * betaRadialMoment (normalizedBetaG t k) r (fun _ => 1)) *
      (conj r * conj (betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)))) =
    (r * conj r) * ((t : ℂ) * betaRadialMoment (normalizedBetaG t k) r (fun _ => 1) *
      conj (betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)))) by ring,
    hUnit, one_mul]
  have hI := radial_moment_error_of_integrable hr hE (continuous_const (y := (1 : ℂ)))
  have hW : betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)) =
      (betaD t k : ℂ) * betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ)) +
      betaRadialMoment (normalizedBetaError t k) r (fun s => 1 - (s : ℂ)) :=
    radial_moment_error_of_integrable hr hE (continuous_const.sub continuous_ofReal)
  have hT := radial_moment_error_of_integrable hr hE continuous_ofReal
  generalize h : betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)) = W at hW ⊢
  rw [hT, hI, hW]
  simp only [map_add, map_mul, conj_ofReal]
  ring

private theorem radial_cpow_hasDerivAt {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) (p : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun a : ℝ => (1 + (a : ℂ) * r) ^ (p : ℂ))
      ((p : ℂ) * r * limitingBetaG p ((s : ℂ) * r)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).mul_const r).const_add 1
  simpa only [limitingBetaG, id_eq, one_mul, ofReal_sub, ofReal_one,
    mul_assoc, mul_comm, mul_left_comm] using
    (h.cpow_const (c := (p : ℂ)) (radial_one_add_mem_slit hr hs)).comp_ofReal

private theorem radial_cpow_primitive {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) (p : ℝ) :
    (p : ℂ) * r * betaRadialMoment (limitingBetaG p) r (fun _ => 1) =
      (1 + r) ^ (p : ℂ) - 1 := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) := radial_cpow_hasDerivAt hr p
    (show 0 ≤ s from ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hs).1)
  have hc := (continuousOn_limitingBetaG hr p).const_mul ((p : ℂ) * r)
  rw [← uIcc_of_le zero_le_one] at hc
  simpa only [betaRadialMoment, one_mul, intervalIntegral.integral_const_mul, ofReal_zero,
    ofReal_one, zero_mul, add_zero, one_cpow] using
    integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

private theorem radial_limiting_weighted_primitive {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0) (t : ℝ) :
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
  have h := integral_eq_sub_of_hasDerivAt hd
    ((hWL.const_mul ((t : ℂ) * r)).sub hF.intervalIntegrable)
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
    (ht : 0 < t) (ht₁ : t < 1) (hsin : Real.sin u ≠ 0)
    (hr : 0 ≤ (exp (-(u : ℂ) * I)).re ∨ (exp (-(u : ℂ) * I)).im ≠ 0) :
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
  have hUnit : r * conj r = 1 := by
    dsimp only [r]
    rw [mul_conj, normSq_eq_norm_sq, ← ofReal_neg, norm_exp_ofReal_mul_I]
    norm_num
  have hDiff : J - W = T := by
    have hc := continuousOn_limitingBetaG hr t
    rw [← uIcc_of_le zero_le_one] at hc
    exact radial_moment_sub hc.intervalIntegrable
      ((continuous_const.sub continuous_ofReal).continuousOn.mul hc).intervalIntegrable
  have hI : 1 + (t : ℂ) * (r * J) = (1 + r) ^ (t : ℂ) := by
    have h := radial_cpow_primitive hr t
    change (t : ℂ) * r * J = (1 + r) ^ (t : ℂ) - 1 at h
    linear_combination h
  have hW := radial_limiting_weighted_primitive hr t
  have hz : exp (((Real.pi - u : ℝ) : ℂ) * I) = -r := by
    rw [ofReal_sub, sub_mul, sub_eq_add_neg, exp_add, exp_pi_mul_I, ← neg_mul, neg_one_mul]
  rw [← Real.cos_pi_sub, ← analyticLimitingCorrelation_eq_integral t ht ht₁
    (θ := Real.pi - u) (by simpa only [Real.sin_pi_sub] using hsin)]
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
  field_simp [ht.ne', htAdd, hsin]

private theorem smooth_error_eq_of_radial_integrable {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hsin : Real.sin u ≠ 0)
    (hr : 0 ≤ (exp (-(u : ℂ) * I)).re ∨ (exp (-(u : ℂ) * I)).im ≠ 0)
    (hE : IntervalIntegrable (fun s : ℝ =>
      normalizedBetaError t k ((s : ℂ) * exp (-(u : ℂ) * I))) volume 0 1) :
    let x := -Real.cos u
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
        betaD t k * limitingCorrelationIntegral t x =
      Neg.neg (r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
        (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u := by
  dsimp only
  have hUnit : ‖exp (-(u : ℂ) * I)‖ = 1 := by rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have h := smooth_numerator_decomposition hr hUnit hE
  dsimp only at h
  rw [← smooth_radial_limiting_eq_integral ht ht₁ hsin hr,
    normalizedBetaSmoothCorrelation, ← h]
  simp only [sub_im, im_ofReal_mul]
  unfold normalizedBetaGRadial betaRadialMoment
  ring

private theorem smooth_error_eq_of_sin_ne_zero {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hsin : Real.sin u ≠ 0) (hcos : 0 ≤ Real.cos u) :
    let x := -Real.cos u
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
        betaD t k * limitingCorrelationIntegral t x =
      Neg.neg (r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
        (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u := by
  have hre : 0 ≤ (exp (-(u : ℂ) * I)).re := by
    rw [← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]
    exact hcos
  exact smooth_error_eq_of_radial_integrable ht ht₁ hsin (.inl hre)
    (radial_error_integrable ht ht₁ hk hre (exp_ne_zero _))

/-- The smooth error splits into the first radial moment of the kernel error, two
product differences, and the normalization correction. The limiting term is the
same beta integral that gives the limiting secant bounds. -/
theorem normalizedBetaSmoothCorrelation_sub_limiting_eq {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hu : 0 < u) (huπ : u < Real.pi) (hcos : 0 ≤ Real.cos u) :
    let x := -Real.cos u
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
        betaD t k * limitingCorrelationIntegral t x =
      Neg.neg (r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
        (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u :=
  smooth_error_eq_of_sin_ne_zero ht ht₁ hk (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne' hcos

private theorem norm_radial_moment_le {f : ℂ → ℂ} {r : ℂ} {w B : ℝ → ℝ}
    (hw : Continuous w) (hB : Continuous B) (hw₀ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ‖f ((s : ℂ) * r)‖ ≤ B s) :
    ‖betaRadialMoment f r (fun s => (w s : ℂ))‖ ≤ ∫ s : ℝ in 0..1, w s * B s := by
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((hw.mul hB).intervalIntegrable 0 1)
  apply Filter.Eventually.of_forall
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hw₀ s hs')]
  exact mul_le_mul_of_nonneg_left (hf s hs') (hw₀ s hs')

private theorem norm_limitingBetaG_sub_one_le {t : ℝ} (ht₁ : t < 1)
    {r : ℂ} (hr : 0 ≤ r.re) :
    ‖limitingBetaG t r - 1‖ ≤ (1 - t) * ‖r‖ := by
  have h := radial_cpow_primitive (.inl hr) (t - 1)
  change ((t - 1 : ℝ) : ℂ) * r * betaRadialMoment (limitingBetaG (t - 1)) r
    (fun _ => 1) = limitingBetaG t r - 1 at h
  have hI : ‖betaRadialMoment (limitingBetaG (t - 1)) r (fun _ => 1)‖ ≤ 1 := by
    simpa using norm_radial_moment_le (f := limitingBetaG (t - 1)) (r := r)
      (w := fun _ => 1) (B := fun _ => 1) continuous_const continuous_const (by simp)
      (fun s hs => norm_limitingBetaG_le_one (radial_re_nonneg hr hs.1) (by linarith))
  rw [← h, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht₁), neg_sub]
  exact mul_le_of_le_one_right (by positivity) hI

private theorem norm_limiting_moments_of_bounds {t B C : ℝ}
    {r : ℂ} (hr : 0 ≤ r.re ∨ r.im ≠ 0)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖limitingBetaG t ((s : ℂ) * r)‖ ≤ B)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, ‖limitingBetaG t ((s : ℂ) * r) - 1‖ ≤ C * s) :
    let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
    let W := betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ))
    ‖J‖ ≤ B ∧ ‖W‖ ≤ B / 2 ∧ ‖J * conj W - (1 / 2 : ℂ)‖ ≤ (B / 4 + 1 / 6) * C := by
  dsimp only
  let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
  let W := betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ))
  let w : ℝ → ℝ := fun s => 1 - s
  have hw : Continuous w := continuous_const.sub continuous_id
  have hw₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ w s := sub_nonneg.mpr hs.2
  have hJ : ‖J‖ ≤ B := by
    simpa [J] using norm_radial_moment_le (w := fun _ => 1) (B := fun _ => B)
      continuous_const continuous_const (by simp) hn
  have hWInt : (∫ s : ℝ in 0..1, w s) = 1 / 2 := by
    unfold w
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_id]
    · norm_num
    · exact continuous_const.intervalIntegrable 0 1
    · exact continuous_id.intervalIntegrable 0 1
  have hW : ‖W‖ ≤ B / 2 := by
    have h := norm_radial_moment_le (B := fun _ => B) hw continuous_const hw₀ hn
    rw [intervalIntegral.integral_mul_const, hWInt] at h
    rw [show B / 2 = 1 / 2 * B by ring]
    simpa only [W, w, ofReal_sub, ofReal_one] using h
  have hL : ContinuousOn (fun s : ℝ => limitingBetaG t ((s : ℂ) * r)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_limitingBetaG hr t
  have hDiffMoment (v : ℝ → ℝ) (hv : Continuous v) :
      betaRadialMoment (fun z => limitingBetaG t z - 1) r (fun s => (v s : ℂ)) =
      betaRadialMoment (limitingBetaG t) r (fun s => (v s : ℂ)) -
        ((∫ s : ℝ in 0..1, v s : ℝ) : ℂ) := by
    have hvC : Continuous (fun s : ℝ => (v s : ℂ)) := continuous_ofReal.comp hv
    unfold betaRadialMoment
    simp only [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_ofReal]
    · exact (hvC.continuousOn.mul hL).intervalIntegrable
    · exact hvC.intervalIntegrable 0 1
  have hδ : Continuous (fun s : ℝ => C * s) := continuous_id.const_mul _
  have hJdiff : ‖J - 1‖ ≤ C / 2 := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := r)
      (w := fun _ => 1) continuous_const hδ (by simp) hdiff
    rw [hDiffMoment _ continuous_const] at h
    norm_num at h
    have hInt : (∫ s : ℝ in 0..1, C * s) = C / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring
    exact h.trans_eq hInt
  have hWmoment : (∫ s : ℝ in 0..1, w s * (C * s)) = C / 6 := by
    simp only [w, show ∀ s : ℝ, (1 - s) * (C * s) = C * (s - s ^ 2) by
      intro s
      ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, integral_id, integral_pow]
    · norm_num <;> ring
    · exact continuous_id.intervalIntegrable 0 1
    · exact (continuous_id.pow 2).intervalIntegrable 0 1
  have hConst : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hWdiff : ‖W - (1 / 2 : ℂ)‖ ≤ C / 6 := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := r) hw hδ hw₀ hdiff
    rw [hDiffMoment _ hw, hWInt, hConst, hWmoment] at h
    simpa only [W, w, ofReal_sub, ofReal_one] using h
  refine ⟨hJ, hW, ?_⟩
  change ‖J * conj W - (1 / 2 : ℂ)‖ ≤ _
  have hcenter : J * conj W - (1 / 2 : ℂ) =
      (J - 1) * conj W + conj (W - (1 / 2 : ℂ)) := by
    rw [map_sub, ← hConst, conj_ofReal, hConst]
    ring
  rw [hcenter]
  calc
    _ ≤ ‖(J - 1) * conj W‖ + ‖conj (W - (1 / 2 : ℂ))‖ := norm_add_le _ _
    _ = ‖J - 1‖ * ‖W‖ + ‖W - (1 / 2 : ℂ)‖ := by rw [norm_mul, norm_conj, norm_conj]
    _ ≤ (C / 2) * (B / 2) + C / 6 :=
      add_le_add (mul_le_mul hJdiff hW (norm_nonneg _) ((norm_nonneg _).trans hJdiff)) hWdiff
    _ = _ := by ring

private theorem norm_limiting_moments {t : ℝ} (ht₁ : t < 1)
    {r : ℂ} (hr : 0 ≤ r.re) (hrUnit : ‖r‖ = 1) :
    let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
    let W := betaRadialMoment (limitingBetaG t) r (fun s => 1 - (s : ℂ))
    ‖J‖ ≤ 1 ∧ ‖W‖ ≤ 1 / 2 ∧ ‖J * conj W - (1 / 2 : ℂ)‖ ≤ (5 / 12) * (1 - t) := by
  have hn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖limitingBetaG t ((s : ℂ) * r)‖ ≤ 1 :=
    norm_limitingBetaG_le_one (radial_re_nonneg hr hs.1) ht₁
  have hdiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖limitingBetaG t ((s : ℂ) * r) - 1‖ ≤ (1 - t) * s := by
    simpa only [norm_mul, norm_real, Real.norm_of_nonneg hs.1, hrUnit, mul_one] using
      norm_limitingBetaG_sub_one_le ht₁ (radial_re_nonneg hr hs.1)
  obtain ⟨hJ, hW, hC⟩ := norm_limiting_moments_of_bounds (.inl hr) hn hdiff
  exact ⟨hJ, hW, hC.trans_eq (by ring)⟩

private theorem betaD_sub_one_bound_tsq {t T : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hT : t ≤ T) {k : ℕ} (hk : 0 < k) :
    ‖(t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)‖ ≤ T^2 / (k : ℝ) := by
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h : 1 - betaD t k = t / ((k : ℝ) + 1 + t) := by
    unfold betaD
    field_simp
    ring
  rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, norm_real, norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht.le, Real.norm_eq_abs, abs_of_nonneg hd,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hd₁), neg_sub, h]
  calc
    _ ≤ T * 1 * (T / (k : ℝ)) := by gcongr <;> linarith
    _ = _ := by ring

private theorem betaD_sub_one_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    ‖(t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)‖ ≤ 1 / (k : ℝ) := by
  simpa using betaD_sub_one_bound_tsq ht ht₁ ht₁.le hk

private theorem abs_smooth_error_le_of_parameter_bound {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {T₀ : ℝ} (hT₀ : t ≤ T₀) {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    {a : ℝ} (ha : 0 ≤ a) (hcos : a ≤ Real.cos u) :
    let e := (1 - t) / (k : ℝ)
    let b := a / (1 + a)
    |normalizedBetaSmoothCorrelation t k u -
        betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤
      ((1 / 3 - b / 4) + T₀ * ((101 / 200) * (1 / 2 - b / 3) +
        (1 / 6 - b / 12)) + T₀^2 * (5 / 12)) * e / Real.sin u := by
  dsimp only
  let r := exp (-(u : ℂ) * I)
  let J := fun f => betaRadialMoment f r (fun _ => 1)
  let W := fun f => betaRadialMoment f r (fun s => 1 - (s : ℂ))
  let T := fun f => betaRadialMoment f r (fun s => (s : ℂ))
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  let e := (1 - t) / (k : ℝ)
  let b := a / (1 + a)
  have hre : r.re = Real.cos u := by
    dsimp only [r]
    rw [← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]
  have hUnit : ‖r‖ = 1 := by
    dsimp only [r]
    rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have hr : 0 ≤ r.re := ha.trans (hre ▸ hcos)
  have hk₀ : 0 < k := by omega
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < e := div_pos (sub_pos.mpr ht₁) (Nat.cast_pos.mpr hk₀)
  have hb : 0 ≤ b := div_nonneg ha (by positivity)
  have hTnonneg : 0 ≤ T₀ := ht.le.trans hT₀
  have htN : ‖(t : ℂ)‖ ≤ T₀ := by
    rw [norm_real, Real.norm_of_nonneg ht.le]
    exact hT₀
  have hdN : ‖d‖ ≤ 1 := by
    have hd₀ : 0 ≤ betaD t k := by unfold betaD; positivity
    rw [show d = (betaD t k : ℂ) from rfl, norm_real, Real.norm_of_nonneg hd₀]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hη : ‖J η‖ ≤ e * (1 / 2 - b / 3) ∧
      ‖W η‖ ≤ e * (1 / 6 - b / 12) ∧ ‖T η‖ ≤ e * (1 / 3 - b / 4) := by
    simpa only [J, W, T, η, e, b, betaRadialMoment, one_mul] using
      norm_radial_normalizedBetaError_le ht ht₁ hk₀ hUnit ha (hre ▸ hcos)
  obtain ⟨hJη, hWη, hTη⟩ := hη
  obtain ⟨hJL, hWL, hCenter⟩ := norm_limiting_moments ht₁ hr hUnit
  have hWg : ‖W g‖ ≤ 101 / 200 := by
    have hD : W g = d * W L + W η :=
      radial_moment_error ht ht₁ hk₀ hr (fun h => by simp [h] at hUnit)
        (continuous_const.sub continuous_ofReal)
    have he₁ : e ≤ 1 / 59 := by
      dsimp only [e]
      exact div_le_div_iff₀ (Nat.cast_pos.mpr hk₀) (by norm_num) |>.mpr (by linarith)
    have hWη' : ‖W η‖ ≤ e / 6 := hWη.trans (by
      nlinarith [mul_nonneg he.le hb])
    rw [hD]
    calc
      _ ≤ ‖d * W L‖ + ‖W η‖ := norm_add_le _ _
      _ ≤ (1 : ℝ) * (1 / 2) + e / 6 := by
        rw [norm_mul]
        gcongr
      _ ≤ _ := by linarith
  have hCoeff := betaD_sub_one_bound_tsq ht ht₁ hT₀ hk₀
  let A := r * T η
  let B := J η * conj (W g)
  let E := d * J L * conj (W η)
  let F := (t : ℂ) * d * (d - 1) * (J L * conj (W L) - (1 / 2 : ℂ))
  have hA : ‖A‖ ≤ e * (1 / 3 - b / 4) := by
    simpa only [A, norm_mul, hUnit, one_mul] using hTη
  have hB : ‖B‖ ≤ e * (1 / 2 - b / 3) * (101 / 200) := by
    dsimp only [B]
    rw [norm_mul, norm_conj]
    exact mul_le_mul hJη hWg (norm_nonneg _) ((norm_nonneg _).trans hJη)
  have hE : ‖E‖ ≤ e * (1 / 6 - b / 12) := by
    dsimp only [E]
    rw [norm_mul, norm_mul, norm_conj]
    calc
      _ ≤ (1 : ℝ) * 1 * ‖W η‖ := by gcongr
      _ ≤ _ := by simpa only [mul_one, one_mul] using hWη
  have hF : ‖F‖ ≤ T₀^2 * (5 / 12) * e := by
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ (T₀^2 / (k : ℝ)) * ((5 / 12) * (1 - t)) := by gcongr
      _ = _ := by unfold e; ring
  have hIm :
      (A + (t : ℂ) * (B + E) + (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im =
        (A + (t : ℂ) * (B + E) + F).im := by
    have hReal : ((t : ℂ) * d * (d - 1) * (1 / 2 : ℂ)).im = 0 := by
      change ((t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1) * (1 / 2 : ℂ)).im = 0
      have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hHalf, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ofReal_im]
    rw [show (t : ℂ) * d * (d - 1) * (J L * conj (W L)) =
      F + (t : ℂ) * d * (d - 1) * (1 / 2 : ℂ) by dsimp only [F]; ring,
      ← add_assoc, add_im, hReal, add_zero]
  have hExact := normalizedBetaSmoothCorrelation_sub_limiting_eq ht ht₁ hk₀ hu huπ (ha.trans hcos)
  change _ = Neg.neg (A + (t : ℂ) * (B + E) +
    (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u at hExact
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu huπ
  rw [hExact, hIm, abs_div, abs_neg, abs_of_pos hsin]
  apply div_le_div_of_nonneg_right _ hsin.le
  calc
    _ ≤ ‖A + (t : ℂ) * (B + E) + F‖ := abs_im_le_norm _
    _ ≤ (‖A‖ + ‖(t : ℂ) * (B + E)‖) + ‖F‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (‖A‖ + T₀ * (‖B‖ + ‖E‖)) + ‖F‖ := by
      have hProduct : ‖(t : ℂ) * (B + E)‖ ≤ T₀ * (‖B‖ + ‖E‖) := by
        rw [norm_mul]
        exact mul_le_mul htN (norm_add_le _ _) (norm_nonneg _) (ht.le.trans hT₀)
      exact add_le_add_left (add_le_add_right hProduct _) _
    _ ≤ _ := by
      change _ ≤ ((1 / 3 - b / 4) + T₀ * ((101 / 200) * (1 / 2 - b / 3) +
        (1 / 6 - b / 12)) + T₀^2 * (5 / 12)) * e
      have hBE := mul_le_mul_of_nonneg_left (add_le_add hB hE) (ht.le.trans hT₀)
      linarith only [hA, hBE, hF]

private theorem abs_smooth_error_le {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 65 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    {a : ℝ} (ha : 0 ≤ a) (hcos : a ≤ Real.cos u) :
    let e := (1 - t) / (k : ℝ)
    let b := a / (1 + a)
    |normalizedBetaSmoothCorrelation t k u -
        betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤
      ((1 / 3 - b / 4) + (101 / 200) * (1 / 2 - b / 3) +
        (1 / 6 - b / 12) + 5 / 12) * e / Real.sin u := by
  convert abs_smooth_error_le_of_parameter_bound ht ht₁ ht₁.le (by omega : 59 ≤ k) hu huπ ha hcos using 1 <;> ring

private theorem smooth_error_real_arc_bounds {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 65 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hleft : -(3 / 4) ≤ -Real.cos u)
    (hright : -Real.cos u ≤ 0) :
    let x := -Real.cos u
    let e := (1 - t) / (k : ℝ)
    let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
    (x ≤ -(1 / 2) → |Δ| < (73 / 50) * e) ∧
    (-(1 / 2) ≤ x → |Δ| < (9 / 5) * e) := by
  dsimp only
  let e := (1 - t) / (k : ℝ)
  have he : 0 < e := div_pos (sub_pos.mpr ht₁) (Nat.cast_pos.mpr (by omega))
  have hc₀ : 0 ≤ Real.cos u := by linarith
  have hc₁ : Real.cos u ≤ 3 / 4 := by linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hs' : 13 / 20 < Real.sin u := by
    by_contra! h
    have hcSq := mul_nonneg (sub_nonneg.mpr hc₁) (show 0 ≤ 3 / 4 + Real.cos u by positivity)
    have hsSq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 13 / 20 + Real.sin u by positivity)
    nlinarith [Real.sin_sq_add_cos_sq u]
  constructor
  · intro hx
    by_cases hc : 7 / 10 ≤ Real.cos u
    · have hs₀ : 33 / 50 < Real.sin u := by
        by_contra! h
        have hcosSq := mul_nonneg (sub_nonneg.mpr hc₁)
          (show 0 ≤ 3 / 4 + Real.cos u by positivity)
        have hsinSq := mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 33 / 50 + Real.sin u by positivity)
        nlinarith only [hcosSq, hsinSq, Real.sin_sq_add_cos_sq u]
      have h := abs_smooth_error_le ht ht₁ hk hu huπ (a := 7 / 10) (by norm_num) hc
      apply h.trans_lt
      apply (div_lt_iff₀ hs).mpr
      change _ * e < (73 / 50) * e * Real.sin u
      have hmul := mul_lt_mul_of_pos_left hs₀ he
      norm_num
      nlinarith only [hmul, he]
    · have hs₀ : 71 / 100 < Real.sin u := by
        by_contra! h
        have hcosSq := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hc))
          (show 0 ≤ 7 / 10 + Real.cos u by positivity)
        have hsinSq := mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 71 / 100 + Real.sin u by positivity)
        nlinarith only [hcosSq, hsinSq, Real.sin_sq_add_cos_sq u]
      have h := abs_smooth_error_le ht ht₁ hk hu huπ (a := 1 / 2) (by norm_num) (by linarith)
      apply h.trans_lt
      apply (div_lt_iff₀ hs).mpr
      change _ * e < (73 / 50) * e * Real.sin u
      have hmul := mul_lt_mul_of_pos_left hs₀ he
      norm_num
      nlinarith only [hmul, he]
  · intro _
    have h := abs_smooth_error_le ht ht₁ hk hu huπ (a := 0) le_rfl hc₀
    apply h.trans_lt
    apply (div_lt_iff₀ hs).mpr
    change _ * e < (9 / 5) * e * Real.sin u
    have hmul := mul_lt_mul_of_pos_left hs' he
    norm_num
    nlinarith only [hmul, he]

/-- The strict bounds for the smooth error on both real intervals.
Here the degree is `k + 2` and the real coordinate is `x = -cos u`. -/
theorem abs_normalizedBetaSmoothCorrelation_sub_limiting_lt {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 129 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hleft : -(3 / 4) ≤ -Real.cos u)
    (hright : -Real.cos u ≤ 0) :
    let x := -Real.cos u
    let e := (1 - t) / (k : ℝ)
    let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
    (x ≤ -(1 / 2) → |Δ| < (37 / 25) * e) ∧
    (-(1 / 2) ≤ x → |Δ| < (9 / 5) * e) := by
  obtain ⟨h₁, h₂⟩ := smooth_error_real_arc_bounds
    ht ht₁ (by omega : 65 ≤ k) hu huπ hleft hright
  refine ⟨fun hx => (h₁ hx).trans_le ?_, h₂⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
