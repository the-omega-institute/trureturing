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
import D5.S3.Analytic.Polynomial.DencilLimitingSecant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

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

private theorem betaD_sub_one_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    ‖(t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)‖ ≤ 1 / (k : ℝ) := by
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, norm_real, norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht.le, Real.norm_eq_abs, abs_of_nonneg hd,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hd₁), neg_sub]
  have htd : t * betaD t k ≤ 1 :=
    (mul_le_mul ht₁.le hd₁ hd (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hd₁) htd).trans ?_
  have h : 1 - betaD t k = t / ((k : ℝ) + 1 + t) := by
    unfold betaD
    field_simp
    ring
  rw [h]
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  exact (div_le_div_iff₀ (by positivity) hk₀).mpr
    (by nlinarith [mul_nonneg hk₀.le (sub_nonneg.mpr ht₁.le)])

private theorem abs_smooth_error_le {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    {a : ℝ} (ha : 0 ≤ a) (hcos : a ≤ Real.cos u) :
    let e := (1 - t) / (k : ℝ)
    let b := a / (1 + a)
    |normalizedBetaSmoothCorrelation t k u -
        betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤
      ((1 / 3 - b / 4) + (101 / 200) * (1 / 2 - b / 3) +
        (1 / 6 - b / 12) + 5 / 12) * e / Real.sin u := by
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
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < e := div_pos (sub_pos.mpr ht₁) (Nat.cast_pos.mpr hk₀)
  have hb : 0 ≤ b := div_nonneg ha (by positivity)
  have htN : ‖(t : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg ht.le]
    exact ht₁.le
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
    have he₁ : e ≤ 1 / 153 := by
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
  have hCoeff := betaD_sub_one_bound ht ht₁ hk₀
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
  have hF : ‖F‖ ≤ (5 / 12) * e := by
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((5 / 12) * (1 - t)) := by gcongr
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
    _ ≤ (‖A‖ + (‖B‖ + ‖E‖)) + ‖F‖ := by
      have hProduct : ‖(t : ℂ) * (B + E)‖ ≤ ‖B‖ + ‖E‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) htN).trans (norm_add_le _ _)
      exact add_le_add_left (add_le_add_right hProduct _) _
    _ ≤ _ := by
      change _ ≤ ((1 / 3 - b / 4) + (101 / 200) * (1 / 2 - b / 3) +
        (1 / 6 - b / 12) + 5 / 12) * e
      linarith only [hA, hB, hE, hF]

private theorem abs_smooth_error_lt_on_middle_arcs {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hleft : -(3 / 4) ≤ -Real.cos u)
    (hright : -Real.cos u ≤ 0) :
    let x := -Real.cos u
    let e := (1 - t) / (k : ℝ)
    let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
    (x ≤ -(1 / 2) → |Δ| < (37 / 25) * e) ∧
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
    by_cases hc : 5 / 8 ≤ Real.cos u
    · have hs₀ : 33 / 50 < Real.sin u := by
        by_contra! h
        have hcosSq := mul_nonneg (sub_nonneg.mpr hc₁)
          (show 0 ≤ 3 / 4 + Real.cos u by positivity)
        have hsinSq := mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 33 / 50 + Real.sin u by positivity)
        nlinarith only [hcosSq, hsinSq, Real.sin_sq_add_cos_sq u]
      have h := abs_smooth_error_le ht ht₁ hk hu huπ (a := 5 / 8) (by norm_num) hc
      apply h.trans_lt
      apply (div_lt_iff₀ hs).mpr
      change _ * e < (37 / 25) * e * Real.sin u
      have hmul := mul_lt_mul_of_pos_left hs₀ he
      norm_num
      nlinarith only [hmul, he]
    · have hs₀ : 3 / 4 < Real.sin u := by
        by_contra! h
        have hcosSq := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hc))
          (show 0 ≤ 5 / 8 + Real.cos u by positivity)
        have hsinSq := mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 3 / 4 + Real.sin u by positivity)
        nlinarith only [hcosSq, hsinSq, Real.sin_sq_add_cos_sq u]
      have h := abs_smooth_error_le ht ht₁ hk hu huπ (a := 1 / 2) (by norm_num) (by linarith)
      apply h.trans_lt
      apply (div_lt_iff₀ hs).mpr
      change _ * e < (37 / 25) * e * Real.sin u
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
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 161 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hleft : -(3 / 4) ≤ -Real.cos u)
    (hright : -Real.cos u ≤ 0) :
    let x := -Real.cos u
    let e := (1 - t) / (k : ℝ)
    let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
    (x ≤ -(1 / 2) → |Δ| < (31 / 20) * e) ∧
    (-(1 / 2) ≤ x → |Δ| < (9 / 5) * e) := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := abs_smooth_error_lt_on_middle_arcs ht ht₁ (by omega : 153 ≤ k)
    hu huπ hleft hright
  exact ⟨fun hx => (h₁ hx).trans_le (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)), h₂⟩

private def betaAngle (u : ℝ) : ℂ := exp (-(u : ℂ) * I)

private theorem betaAngle_re (u : ℝ) : (betaAngle u).re = Real.cos u := by
  rw [betaAngle, ← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]

private theorem betaAngle_norm (u : ℝ) : ‖betaAngle u‖ = 1 := by
  rw [betaAngle, ← ofReal_neg, norm_exp_ofReal_mul_I]

@[simp] private theorem betaAngle_zero : betaAngle 0 = 1 := by simp [betaAngle]

private theorem betaAngle_hasDerivAt (u : ℝ) :
    HasDerivAt betaAngle (betaAngle u * -I) u := by
  have h := (Complex.hasDerivAt_exp (-(u : ℂ) * I)).comp u
    (((hasDerivAt_id (u : ℂ)).comp_ofReal).neg.mul_const I)
  change HasDerivAt (fun v : ℝ => exp (-(v : ℂ) * I)) (_ * -I) u
  simpa [betaAngle, Function.comp_def] using h

private theorem radial_moment_hasDerivAt {f : ℂ → ℂ} {B : ℝ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B)
    {w : ℝ → ℂ} (hw : Continuous w) {r : ℂ} (hr : 0 < r.re) :
    IntervalIntegrable (fun s : ℝ => w s * ((s : ℂ) * deriv f ((s : ℂ) * r))) volume 0 1 ∧
    HasDerivAt (fun v => betaRadialMoment f v w)
      (∫ s : ℝ in 0..1, w s * ((s : ℂ) * deriv f ((s : ℂ) * r))) r := by
  let U : Set ℂ := {v | r.re / 2 < v.re}
  have hrU : r ∈ U := by
    change r.re / 2 < r.re
    linarith
  have hU : U ∈ 𝓝 r := (isOpen_lt continuous_const continuous_re).mem_nhds hrU
  let H : Set ℂ := {z | 0 < z.re}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_re
  have hfOn : DifferentiableOn ℂ f H := fun z hz => (hf z hz).differentiableWithinAt
  have hD : ContinuousOn (deriv f) H :=
    ((hfOn.analyticOnNhd hH).contDiffOn (n := 1) hH.uniqueDiffOn).continuousOn_deriv_of_isOpen hH le_rfl
  let F (v : ℂ) (s : ℝ) := w s * f ((s : ℂ) * v)
  let D (v : ℂ) (s : ℝ) := w s * ((s : ℂ) * deriv f ((s : ℂ) * v))
  have hpos (v : ℂ) (hv : v ∈ U) (s : ℝ) (hs : 0 < s) :
      0 < ((s : ℂ) * v).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hs (lt_trans (by positivity) hv)
  have hF (v : ℂ) (hv : v ∈ U) : ContinuousOn (F v) (Ioo 0 1) := by
    exact hw.continuousOn.mul (hfOn.continuousOn.comp
      (continuous_ofReal.mul continuous_const).continuousOn (fun s hs => hpos v hv s hs.1))
  have hD₀ : ContinuousOn (D r) (Ioo 0 1) := by
    exact hw.continuousOn.mul (continuous_ofReal.continuousOn.mul (hD.comp
      (continuous_ofReal.mul continuous_const).continuousOn
      (fun s hs => hpos r hrU s hs.1)))
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with s hs
    exact hs.mpr
  have hμ : volume.restrict (uIoc (0 : ℝ) 1) = volume.restrict (Ioo 0 1) := by
    rw [uIoc_of_le zero_le_one]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hFint : IntervalIntegrable (F r) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hBound := (hw.norm.mul (continuous_const (y := B))).intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hBound
    apply hBound.mono' ((hF r hrU).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact norm_mul (w s) _ ▸ mul_le_mul_of_nonneg_left (hB _ (hpos r hrU s hs.1)) (norm_nonneg _)
  have hCauchy (v : ℂ) (hv : v ∈ U) (s : ℝ) (hs : 0 < s) : ‖D v s‖ ≤ ‖w s‖ * (4 * B / r.re) := by
    let z := (s : ℂ) * v
    have hradius : 0 < s * r.re / 4 := by positivity
    have hsub : Metric.closedBall z (s * r.re / 4) ⊆ H := by
      intro y hy
      have hy' : ‖y - z‖ ≤ s * r.re / 4 := by simpa [dist_eq_norm] using hy
      have hz : z.re = s * v.re := by simp [z, mul_re]
      have hh := (re_le_norm (z - y)).trans (by rw [norm_sub_rev])
      rw [sub_re, hz] at hh
      change 0 < y.re
      have hv' : r.re / 2 < v.re := hv
      nlinarith only [hy', hh, mul_lt_mul_of_pos_left hv' hs, mul_pos hs hr]
    have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hradius
      ((hfOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
      (fun y hy => hB y (hsub (Metric.sphere_subset_closedBall hy)))
    unfold D
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      s * ‖deriv f z‖ ≤ s * (B / (s * r.re / 4)) := mul_le_mul_of_nonneg_left hd hs.le
      _ = 4 * B / r.re := by field_simp
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun s => ‖w s‖ * (4 * B / r.re)) hU
    (Filter.eventually_of_mem hU (fun v hv => by
      rw [hμ]
      exact (hF v hv).aestronglyMeasurable measurableSet_Ioo))
    hFint (hμ ▸ hD₀.aestronglyMeasurable measurableSet_Ioo)
    (hae.mono fun s hs hs' v hv => hCauchy v hv s (hs hs').1)
    ((hw.norm.mul continuous_const).intervalIntegrable 0 1)
    (hae.mono fun s hs hs' v hv => by
      have hZ := (hasDerivAt_id v).const_mul (s : ℂ)
      have h := (hf _ (hpos v hv s (hs hs').1)).hasDerivAt.comp v hZ
      exact (h.const_mul (w s)).congr_deriv (by simp [D, mul_comm]))

private theorem angular_moment_hasDerivAt {f : ℂ → ℂ} {B : ℝ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B)
    {w : ℝ → ℂ} (hw : Continuous w) :
    IntervalIntegrable (fun s : ℝ => w s * ((s : ℂ) * deriv f (s : ℂ))) volume 0 1 ∧
    HasDerivAt (fun u => betaRadialMoment f (betaAngle u) w)
      (betaRadialMoment (fun z => z * deriv f z) 1 w * -I) 0 := by
  obtain ⟨hi, hd⟩ := radial_moment_hasDerivAt hf hB hw (r := 1) (by simp)
  refine ⟨by simpa only [mul_one] using hi, ?_⟩
  have h : HasDerivAt (fun v => betaRadialMoment f v w)
      (betaRadialMoment (fun z => z * deriv f z) 1 w) (betaAngle 0) := by
    simpa only [betaAngle_zero, betaRadialMoment, mul_one] using hd
  refine (h.scomp 0 (betaAngle_hasDerivAt 0)).congr_deriv ?_
  rw [smul_eq_mul, betaAngle_zero, one_mul, mul_comm]

private theorem hasDerivAt_div_sin_limit {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h0 : f 0 = 0) :
    Filter.Tendsto (fun u => f u / Real.sin u) (𝓝[≠] 0) (𝓝 d) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).div Real.tendsto_sin_div_nhdsNE_zero one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ))] with u hu
  have hne : u ≠ 0 := hu
  simp only [Pi.div_apply, slope, sub_zero, h0, vsub_eq_sub, smul_eq_mul]
  by_cases hs : Real.sin u = 0
  · simp [hs]
  · field_simp

private theorem differentiableAt_limitingBetaG (t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (limitingBetaG t) z :=
  ((hasDerivAt_id z).const_add (1 : ℂ) |>.cpow_const
    (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))).differentiableAt

private theorem differentiableAt_normalizedBetaG {t : ℝ} (ht₁ : t < 1) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (normalizedBetaG t k) z := by
  unfold normalizedBetaG
  have hden : 1 + z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))
  have hInv : DifferentiableAt ℂ (fun v : ℂ => (1 + v)⁻¹) z :=
    (differentiableAt_id.const_add 1).inv hden
  exact (hInv.const_mul _).mul
    ((hasDerivAt_complexBetaLeft t ht₁ k (mem_slitPlane_iff.mpr (.inl hz))).differentiableAt.div_const _)

private theorem differentiableAt_normalizedBetaError {t : ℝ} (ht₁ : t < 1) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (normalizedBetaError t k) z :=
  (differentiableAt_normalizedBetaG ht₁ k hz).sub
    ((differentiableAt_limitingBetaG t hz).const_mul _)

private theorem norm_normalizedBetaError_le_eps {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖normalizedBetaError t k z‖ ≤ (1 - t) / (k : ℝ) := by
  have hden : ‖z‖ ≤ ‖1 + z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, add_im, one_re, one_im, zero_add]
    nlinarith
  have hn : 0 < ‖1 + z‖ := norm_pos_iff.mpr
    (slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith))))
  exact (norm_normalizedBetaError_le ht ht₁ hk hz).trans
    (mul_le_of_le_one_right (by positivity) ((div_le_one hn).mpr hden))

private theorem norm_normalizedBetaG_le_one_add_eps {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖normalizedBetaG t k z‖ ≤ 1 + (1 - t) / (k : ℝ) := by
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  calc
    _ = ‖(betaD t k : ℂ) * limitingBetaG t z + normalizedBetaError t k z‖ := by
      simp only [limitingBetaG, normalizedBetaError, add_sub_cancel]
    _ ≤ ‖(betaD t k : ℂ) * limitingBetaG t z‖ + ‖normalizedBetaError t k z‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd]
      exact add_le_add
        ((mul_le_of_le_one_right hd (norm_limitingBetaG_le_one hz ht₁)).trans hd₁)
        (norm_normalizedBetaError_le_eps ht ht₁ hk hz)

private theorem limitingBetaG_real (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ a : ℝ, limitingBetaG t (s : ℂ) = a := by
  exact ⟨(1 + s) ^ (t - 1), by rw [limitingBetaG, ofReal_cpow (by positivity), ofReal_add, ofReal_one]⟩

private theorem normalizedBetaG_real (t : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ a : ℝ, normalizedBetaG t k (s : ℂ) = a := by
  let F (y : ℝ) := y ^ k * (1 - y) ^ (-t) * (y + s) ^ t
  have h : complexBetaLeft t k (s : ℂ) = ((∫ y in (0 : ℝ)..1, F y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, complexBetaLeft]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hyS : 0 ≤ y + s := add_nonneg hy.1.le hs
    simp only [F, ofReal_mul, ofReal_cpow hyS, ofReal_add]
  refine ⟨betaD t k * (1 + s)⁻¹ * ((∫ y in (0 : ℝ)..1, F y) / realBetaIntegral ((k : ℝ) + 1 + t) (1 - t)), ?_⟩
  rw [normalizedBetaG, h]
  push_cast
  rfl

private theorem betaRadialMoment_real {f : ℂ → ℂ} {w : ℝ → ℝ}
    (hf : ∀ s : ℝ, 0 ≤ s → ∃ a : ℝ, f (s : ℂ) = a) :
    ∃ a : ℝ, betaRadialMoment f 1 (fun s => (w s : ℂ)) = a := by
  refine ⟨∫ s in (0 : ℝ)..1, w s * (f (s : ℂ)).re, ?_⟩
  rw [← intervalIntegral.integral_ofReal, betaRadialMoment]
  apply integral_congr_Ioo_of_le zero_le_one
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs.1.le
  simp [ha]

private def angularErrorNumerator (t : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  let r := betaAngle u
  let J f := betaRadialMoment f r (fun _ => 1)
  let W f := betaRadialMoment f r (fun s => 1 - (s : ℂ))
  let T f := betaRadialMoment f r (fun s => (s : ℂ))
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
    (t : ℂ) * d * (d - 1) * (J L * conj (W L))

private theorem angularErrorNumerator_im_zero (t : ℝ) (k : ℕ) :
    (angularErrorNumerator t k 0).im = 0 := by
  have hη (s : ℝ) (hs : 0 ≤ s) : ∃ a : ℝ, normalizedBetaError t k (s : ℂ) = a := by
    obtain ⟨a, ha⟩ := normalizedBetaG_real t k hs
    obtain ⟨b, hb⟩ := limitingBetaG_real t hs
    exact ⟨a - betaD t k * b, by
      change normalizedBetaG t k (s : ℂ) - (betaD t k : ℂ) * limitingBetaG t (s : ℂ) = _
      rw [ha, hb, ofReal_sub, ofReal_mul]⟩
  have hJ {f : ℂ → ℂ} (hf : ∀ s : ℝ, 0 ≤ s → ∃ a : ℝ, f (s : ℂ) = a) :=
    betaRadialMoment_real (w := fun _ => 1) hf
  have hW (f : ℂ → ℂ) (hf : ∀ s : ℝ, 0 ≤ s → ∃ a : ℝ, f (s : ℂ) = a) :
      ∃ a : ℝ, betaRadialMoment f 1 (fun s => 1 - (s : ℂ)) = a := by
    simpa only [ofReal_sub, ofReal_one] using betaRadialMoment_real (w := fun s => 1 - s) hf
  obtain ⟨a, ha⟩ := betaRadialMoment_real (w := id) hη
  obtain ⟨b, hb⟩ := hJ hη
  obtain ⟨c, hc⟩ := hW _ (fun _ => normalizedBetaG_real t k)
  obtain ⟨d, hd⟩ := hJ (fun _ => limitingBetaG_real t)
  obtain ⟨e, he⟩ := hW _ hη
  obtain ⟨f, hf⟩ := hW _ (fun _ => limitingBetaG_real t)
  simp only [ofReal_one, id_eq] at ha hb hd
  unfold angularErrorNumerator
  dsimp only
  rw [betaAngle_zero, ha, hb, hc, hd, he, hf]
  simp only [← ofReal_one, ← ofReal_sub, conj_ofReal, ← ofReal_mul, ← ofReal_add, ofReal_im]

private theorem hasDerivAt_conj_real {f : ℝ → ℂ} {x : ℝ} {a : ℂ} (h : HasDerivAt f a x) :
    HasDerivAt (fun u => conj (f u)) (conj a) x :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h)

private theorem angularErrorNumerator_differentiableAt {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) :
    DifferentiableAt ℝ (angularErrorNumerator t k) 0 := by
  have hη {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaError ht₁ k h)
      (fun _ h => norm_normalizedBetaError_le_eps ht ht₁ hk h.le) hw |>.2
  have hL {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_limitingBetaG t h)
      (fun _ h => norm_limitingBetaG_le_one h.le ht₁) hw |>.2
  have hg {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaG ht₁ k h)
      (fun _ h => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk h.le) hw |>.2
  have hw : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have h := (((betaAngle_hasDerivAt 0).mul (hη continuous_ofReal)).add
    ((((hη (continuous_const (y := (1 : ℂ)))).mul (hasDerivAt_conj_real (hg hw))).add
      (((hL (continuous_const (y := (1 : ℂ)))).const_mul (betaD t k : ℂ)).mul
        (hasDerivAt_conj_real (hη hw)))).const_mul (t : ℂ))).add
    (((hL (continuous_const (y := (1 : ℂ)))).mul (hasDerivAt_conj_real (hL hw))).const_mul
      ((t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)))
  exact h.differentiableAt

private def endpointRadialFactor (s : ℝ) : ℝ := s / (1 + s)

private theorem continuousOn_endpointRadialFactor : ContinuousOn endpointRadialFactor (Icc 0 1) :=
  continuous_id.continuousOn.div (continuous_const.add continuous_id).continuousOn
    (fun _ hs => by dsimp; linarith [hs.1])

private theorem endpointRadialFactor_integrals :
    (∫ s in (0 : ℝ)..1, endpointRadialFactor s) = 1 - Real.log 2 ∧
    (∫ s in (0 : ℝ)..1, (1 - s) * endpointRadialFactor s) = 3 / 2 - 2 * Real.log 2 ∧
    (∫ s in (0 : ℝ)..1, s * (endpointRadialFactor s + s / (1 + s)^2)) = 1 - Real.log 2 := by
  let A := fun s : ℝ => s - Real.log (1 + s)
  let B := fun s : ℝ => 2 * s - s^2 / 2 - 2 * Real.log (1 + s)
  let C := fun s : ℝ => s^2 / 2 - Real.log (1 + s) - (1 + s)⁻¹
  have hU (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : 0 < 1 + s := by
    rw [uIcc_of_le zero_le_one] at hs
    linarith [hs.1]
  have hLog (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 + s)⁻¹ s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log (hU s hs).ne').comp s ((hasDerivAt_id s).const_add 1)
  have hA (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt A (endpointRadialFactor s) s :=
    ((hasDerivAt_id s).sub (hLog s hs)).congr_deriv (by
      unfold endpointRadialFactor
      field_simp [(hU s hs).ne']
      all_goals ring)
  have hB (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt B ((1 - s) * endpointRadialFactor s) s :=
    ((((hasDerivAt_id s).const_mul 2).sub (((hasDerivAt_id s).pow 2).div_const 2)).sub
      ((hLog s hs).const_mul 2)).congr_deriv (by
        unfold endpointRadialFactor
        simp only [id_eq]
        field_simp [(hU s hs).ne']
        all_goals ring)
  have hC (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt C (s * (endpointRadialFactor s + s / (1 + s)^2)) s :=
    (((((hasDerivAt_id s).pow 2).div_const 2).sub (hLog s hs)).sub
      (((hasDerivAt_id s).const_add 1).inv (hU s hs).ne')).congr_deriv (by
        unfold endpointRadialFactor
        simp only [id_eq]
        field_simp [(hU s hs).ne']
        all_goals ring)
  have hF := continuousOn_endpointRadialFactor
  have hG : ContinuousOn (fun s : ℝ => s / (1 + s)^2) (Icc 0 1) :=
    continuous_id.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun _ hs => pow_ne_zero _ (by dsimp; linarith [hs.1]))
  rw [← uIcc_of_le zero_le_one] at hF hG
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt hA hF.intervalIntegrable]
    norm_num [A]
  · rw [integral_eq_sub_of_hasDerivAt hB
      (((continuous_const.sub continuous_id).continuousOn.mul hF).intervalIntegrable)]
    norm_num [B]
  · rw [integral_eq_sub_of_hasDerivAt hC
      ((continuous_id.continuousOn.mul (hF.add hG)).intervalIntegrable)]
    norm_num [C]
    ring

private theorem norm_endpoint_moment_le {f : ℂ → ℂ} {w B : ℝ → ℝ}
    (hw : Continuous w) (hB : ContinuousOn B (Icc 0 1))
    (hw₀ : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ w s)
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, ‖f (s : ℂ)‖ ≤ B s) :
    ‖betaRadialMoment f 1 (fun s => (w s : ℂ))‖ ≤ ∫ s : ℝ in 0..1, w s * B s := by
  have h := (hw.continuousOn.mul hB)
  rw [← uIcc_of_le zero_le_one] at h
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ h.intervalIntegrable
  exact Eventually.of_forall fun s hs => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hw₀ s hs), mul_one]
    exact mul_le_mul_of_nonneg_left (hf s hs) (hw₀ s hs)

private theorem norm_deriv_limitingBetaG_scaled_le {t s : ℝ} (ht₁ : t < 1) (hs : 0 < s) :
    ‖(s : ℂ) * deriv (limitingBetaG t) (s : ℂ)‖ ≤ (1 - t) * endpointRadialFactor s := by
  have hz : 1 + (s : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (.inl (by simp; linarith))
  have hd := ((hasDerivAt_id (s : ℂ)).const_add 1).cpow_const hz (c := ((t - 1 : ℝ) : ℂ))
  have he : deriv (limitingBetaG t) (s : ℂ) =
      ((t - 1 : ℝ) : ℂ) * (limitingBetaG t (s : ℂ) / (1 + (s : ℂ))) := by
    rw [show deriv (limitingBetaG t) (s : ℂ) = _ from hd.deriv]
    simp only [id_eq, mul_one, limitingBetaG]
    rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  rw [he, norm_mul, norm_mul, norm_div, norm_real, norm_real, Real.norm_of_nonneg hs.le,
    Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht₁), neg_sub, ← ofReal_one, ← ofReal_add,
    norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ s * ((1 - t) * (1 / (1 + s))) := by
      gcongr
      exact norm_limitingBetaG_le_one (by simpa using hs.le) ht₁
    _ = _ := by unfold endpointRadialFactor; ring

private theorem norm_normalizedBetaG_scaled_deriv_le {t s : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hs : 0 < s) :
    ‖(s : ℂ) * deriv (normalizedBetaG t k) (s : ℂ)‖ ≤
      (1 - t + (1 - t) / (k : ℝ)) * endpointRadialFactor s := by
  have hs' : 0 < (s : ℂ).re := by simpa
  have hη := (differentiableAt_normalizedBetaError ht₁ k hs').hasDerivAt
  have hL := ((differentiableAt_limitingBetaG t hs').hasDerivAt.const_mul (betaD t k : ℂ)).add hη
  have hFun : (fun z => (betaD t k : ℂ) * limitingBetaG t z + normalizedBetaError t k z) =
      normalizedBetaG t k := by
    funext z
    unfold limitingBetaG normalizedBetaError
    ring
  change HasDerivAt (fun z => (betaD t k : ℂ) * limitingBetaG t z + normalizedBetaError t k z) _ _ at hL
  rw [hFun] at hL
  rw [hL.deriv, mul_add, mul_left_comm (s : ℂ)]
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have h1 := norm_deriv_limitingBetaG_scaled_le ht₁ hs
  have h2 := (norm_normalizedBetaError_radial_deriv_le ht ht₁ hk hs).1
  calc
    _ ≤ ‖(betaD t k : ℂ) * ((s : ℂ) * deriv (limitingBetaG t) (s : ℂ))‖ +
      ‖(s : ℂ) * deriv (normalizedBetaError t k) (s : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 - t) * endpointRadialFactor s + ((1 - t) / (k : ℝ)) * endpointRadialFactor s := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans h1) h2
    _ = _ := by ring

private theorem endpoint_moment_bounds {f : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, ‖f (s : ℂ)‖ ≤ B * endpointRadialFactor s) :
    ‖betaRadialMoment f 1 (fun _ => 1)‖ ≤ (31 / 100) * B ∧
    ‖betaRadialMoment f 1 (fun s => 1 - (s : ℂ))‖ ≤ (12 / 100) * B := by
  have hc := continuousOn_endpointRadialFactor.const_mul B
  have h₁ := norm_endpoint_moment_le (w := fun _ => 1) continuous_const hc (by simp) hf
  have h₂ := norm_endpoint_moment_le (w := fun s => 1 - s) (continuous_const.sub continuous_id)
    hc (fun _ hs => sub_nonneg.mpr hs.2) hf
  simp only [ofReal_one, one_mul, intervalIntegral.integral_const_mul,
    endpointRadialFactor_integrals.1] at h₁
  simp only [ofReal_sub, ofReal_one,
    show ∀ s : ℝ, (1 - s) * (B * endpointRadialFactor s) =
      B * ((1 - s) * endpointRadialFactor s) by intro s; ring,
    intervalIntegral.integral_const_mul, endpointRadialFactor_integrals.2.1] at h₂
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  all_goals nlinarith [mul_nonneg hB (sub_nonneg.mpr Real.log_two_gt_d9.le)]

private theorem norm_deriv_mul_conj_le {f g : ℝ → ℂ} {a b : ℂ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    ‖deriv (fun u => f u * conj (g u)) 0‖ ≤ ‖a‖ * ‖g 0‖ + ‖f 0‖ * ‖b‖ := by
  change ‖deriv (f * (fun u => conj (g u))) 0‖ ≤ _
  rw [(hf.mul (hasDerivAt_conj_real hg)).deriv]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, norm_conj])

private theorem norm_angularErrorNumerator_deriv_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) :
    ‖deriv (angularErrorNumerator t k) 0‖ < (94 / 100) * ((1 - t) / (k : ℝ)) := by
  let e := (1 - t) / (k : ℝ)
  let δ := 1 - t
  let d : ℂ := betaD t k
  let η := normalizedBetaError t k
  let L := limitingBetaG t
  let g := normalizedBetaG t k
  let J f u := betaRadialMoment f (betaAngle u) (fun _ => 1)
  let W f u := betaRadialMoment f (betaAngle u) (fun s => 1 - (s : ℂ))
  let T f u := betaRadialMoment f (betaAngle u) (fun s => (s : ℂ))
  let R (f : ℂ → ℂ) (z : ℂ) := z * deriv f z
  have hk₀ : 0 < k := by omega
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < δ := sub_pos.mpr ht₁
  have he : 0 < e := by unfold e; positivity
  have heSmall : e < 1 / 100 := by
    unfold e
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hδ₁ : δ ≤ 1 := by unfold δ; linarith
  have htN : ‖(t : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg ht.le]; exact ht₁.le
  have hdN : ‖d‖ ≤ 1 := by
    dsimp only [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hw : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have hη {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaError ht₁ k h)
      (fun _ h => norm_normalizedBetaError_le_eps ht ht₁ hk₀ h.le) hw
  have hL {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_limitingBetaG t h)
      (fun _ h => norm_limitingBetaG_le_one h.le ht₁) hw
  have hg {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaG ht₁ k h)
      (fun _ h => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀ h.le) hw
  have hJη := (hη (continuous_const (y := (1 : ℂ)))).2
  have hWη := (hη hw).2
  have hJL := (hL (continuous_const (y := (1 : ℂ)))).2
  have hWL := (hL hw).2
  have hWg := (hg hw).2
  have hTη := (hη continuous_ofReal).2
  have hVη := endpoint_moment_bounds (f := η) he.le (fun s hs => by
    have h := norm_normalizedBetaError_le ht ht₁ hk₀ (show 0 ≤ (s : ℂ).re by simpa using hs.1.le)
    have hs₀ := hs.1.le
    simpa [η, e, endpointRadialFactor, ← ofReal_one, ← ofReal_add,
      Real.norm_of_nonneg hs₀, Real.norm_of_nonneg (show 0 ≤ 1 + s by positivity)] using h)
  have hDη := endpoint_moment_bounds (f := R η) he.le (fun s hs =>
    (norm_normalizedBetaError_radial_deriv_le ht ht₁ hk₀ hs.1).1)
  have hDL := endpoint_moment_bounds (f := R L) hδ.le (fun _ hs =>
    norm_deriv_limitingBetaG_scaled_le ht₁ hs.1)
  have hDg := endpoint_moment_bounds (f := R g) (add_nonneg hδ.le he.le) (fun _ hs =>
    norm_normalizedBetaG_scaled_deriv_le ht ht₁ hk₀ hs.1)
  have hVL := norm_limiting_moments ht₁ (r := 1) (by simp) (by simp)
  have hVg : ‖W g 0‖ ≤ 101 / 200 := by
    have h := norm_radial_moment_le (f := g) (r := 1) (w := fun s => 1 - s)
      (B := fun _ => 1 + e) (continuous_const.sub continuous_id) continuous_const
      (fun _ hs => sub_nonneg.mpr hs.2) (fun s hs => by
        simp only [mul_one]
        exact norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀ (by simpa using hs.1))
    have hI : (∫ s : ℝ in 0..1, (1 - s) * (1 + e)) = (1 + e) / 2 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, integral_id]
      · norm_num
        ring
      · exact continuous_const.intervalIntegrable 0 1
      · exact continuous_id.intervalIntegrable 0 1
    rw [hI] at h
    rw [show W g 0 = betaRadialMoment g 1 (fun s => ((1 - s : ℝ) : ℂ)) by
      simp [W, ofReal_sub]]
    linarith
  have hB₁ : ‖deriv (fun u => J η u * conj (W g u)) 0‖ ≤
      ((31 / 100) * (101 / 200) + (31 / 100) * (1212 / 10000)) * e := by
    refine (norm_deriv_mul_conj_le hJη hWg).trans ?_
    simp only [norm_mul, norm_neg, norm_I, mul_one]
    have hJ := hVη.1
    have hD := hDη.1
    have hW : ‖betaRadialMoment (R g) 1 (fun s => 1 - (s : ℂ))‖ ≤ 1212 / 10000 := by
      linarith [hDg.2, hδ₁, heSmall]
    change ‖betaRadialMoment (R η) 1 (fun _ => 1)‖ * ‖W g 0‖ +
      ‖J η 0‖ * ‖betaRadialMoment (R g) 1 (fun s => 1 - (s : ℂ))‖ ≤ _
    have hJ₀ : ‖J η 0‖ ≤ (31 / 100) * e := by simpa [J] using hJ
    calc
      _ ≤ ((31 / 100) * e) * (101 / 200) + ((31 / 100) * e) * (1212 / 10000) := by gcongr
      _ = _ := by ring
  have hB₂ : ‖deriv (fun u => J L u * conj (W η u)) 0‖ ≤
      ((31 / 100) * (12 / 100) + 12 / 100) * e := by
    refine (norm_deriv_mul_conj_le hJL hWη).trans ?_
    simp only [norm_mul, norm_neg, norm_I, mul_one]
    have hJ : ‖J L 0‖ ≤ 1 := by simpa [J] using hVL.1
    have hW : ‖W η 0‖ ≤ (12 / 100) * e := by simpa [W] using hVη.2
    have hD : ‖betaRadialMoment (R L) 1 (fun _ => 1)‖ ≤ (31 / 100) := by linarith [hDL.1]
    have hW' := hDη.2
    change ‖betaRadialMoment (R L) 1 (fun _ => 1)‖ * ‖W η 0‖ +
      ‖J L 0‖ * ‖betaRadialMoment (R η) 1 (fun s => 1 - (s : ℂ))‖ ≤ _
    calc
      _ ≤ (31 / 100) * ((12 / 100) * e) + 1 * ((12 / 100) * e) := by gcongr
      _ = _ := by ring
  have hB₃ : ‖deriv (fun u => J L u * conj (W L u)) 0‖ ≤ (275 / 1000) * δ := by
    refine (norm_deriv_mul_conj_le hJL hWL).trans ?_
    simp only [norm_mul, norm_neg, norm_I, mul_one]
    have hJ : ‖J L 0‖ ≤ 1 := by simpa [J] using hVL.1
    have hW : ‖W L 0‖ ≤ 1 / 2 := by simpa [W] using hVL.2.1
    have hD := hDL.1
    have hW' := hDL.2
    change ‖betaRadialMoment (R L) 1 (fun _ => 1)‖ * ‖W L 0‖ +
      ‖J L 0‖ * ‖betaRadialMoment (R L) 1 (fun s => 1 - (s : ℂ))‖ ≤ _
    calc
      _ ≤ ((31 / 100) * δ) * (1 / 2) + 1 * ((12 / 100) * δ) := by gcongr
      _ = _ := by ring
  have hA : ‖deriv (fun u => betaAngle u * T η u) 0‖ ≤ (31 / 100) * e := by
    change ‖deriv (betaAngle * T η) 0‖ ≤ _
    rw [((betaAngle_hasDerivAt 0).mul hTη).deriv]
    simp only [betaAngle_zero, one_mul]
    have hInt := (hη continuous_ofReal).1
    have hηInt := (radial_error_integrable ht ht₁ hk₀ (r := 1)
      (by simp) one_ne_zero).continuousOn_mul continuous_ofReal.continuousOn
    have hSum : betaRadialMoment (fun z => η z + R η z) 1 (fun s => (s : ℂ)) =
        betaRadialMoment η 1 (fun s => (s : ℂ)) +
          betaRadialMoment (R η) 1 (fun s => (s : ℂ)) := by
      unfold betaRadialMoment
      simp only [mul_add]
      exact intervalIntegral.integral_add hηInt (by simpa only [mul_one] using hInt)
    have hD : -I * betaRadialMoment η 1 (fun s => (s : ℂ)) +
        betaRadialMoment (R η) 1 (fun s => (s : ℂ)) * -I =
        betaRadialMoment (fun z => η z + R η z) 1 (fun s => (s : ℂ)) * -I := by
      rw [hSum]
      ring
    rw [hD, norm_mul, norm_neg, norm_I, mul_one]
    have hG : ContinuousOn (fun s : ℝ => s / (1 + s)^2) (Icc 0 1) :=
      continuous_id.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
        (fun _ hs => pow_ne_zero _ (by dsimp; linarith [hs.1]))
    have hN := norm_endpoint_moment_le (f := fun z => η z + R η z) (w := id)
      continuous_id ((continuousOn_endpointRadialFactor.add hG).const_mul e)
      (fun _ hs => hs.1.le) (fun _ hs => (norm_normalizedBetaError_radial_deriv_le ht ht₁ hk₀ hs.1).2)
    change ‖betaRadialMoment (fun z => η z + R η z) 1 (fun s => (s : ℂ))‖ ≤
      ∫ s : ℝ in 0..1, s * (e * (endpointRadialFactor s + s / (1 + s)^2)) at hN
    simp only [show ∀ s : ℝ, s * (e * (endpointRadialFactor s + s / (1 + s)^2)) =
        e * (s * (endpointRadialFactor s + s / (1 + s)^2)) by intro s; ring,
      intervalIntegral.integral_const_mul, endpointRadialFactor_integrals.2.2] at hN
    exact hN.trans (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr Real.log_two_gt_d9.le)])
  have hA' := (betaAngle_hasDerivAt 0).mul hTη
  have hB₁' := hJη.mul (hasDerivAt_conj_real hWg)
  have hB₂' := hJL.mul (hasDerivAt_conj_real hWη)
  have hB₃' := hJL.mul (hasDerivAt_conj_real hWL)
  have hAll := (hA'.add ((hB₁'.add (hB₂'.const_mul d)).const_mul (t : ℂ))).add
    (hB₃'.const_mul ((t : ℂ) * d * (d - 1)))
  have hDeriv :
      deriv (angularErrorNumerator t k) 0 =
        deriv (fun u => betaAngle u * T η u) 0 +
        (t : ℂ) * (deriv (fun u => J η u * conj (W g u)) 0 +
          d * deriv (fun u => J L u * conj (W η u)) 0) +
        ((t : ℂ) * d * (d - 1)) * deriv (fun u => J L u * conj (W L u)) 0 := by
    change _ = deriv (betaAngle * T η) 0 +
      (t : ℂ) * (deriv (J η * (fun u => conj (W g u))) 0 +
        d * deriv (J L * (fun u => conj (W η u))) 0) +
      ((t : ℂ) * d * (d - 1)) * deriv (J L * (fun u => conj (W L u))) 0
    rw [hA'.deriv, hB₁'.deriv, hB₂'.deriv, hB₃'.deriv]
    have hF : (fun u => betaAngle u * T η u +
          (t : ℂ) * (J η u * conj (W g u) + d * (J L u * conj (W η u))) +
          ((t : ℂ) * d * (d - 1)) * (J L u * conj (W L u))) =
        angularErrorNumerator t k := by
      funext u
      simp only [angularErrorNumerator, J, W, T, d, η, L, g]
      ring
    rw [← hF]
    exact hAll.deriv
  have hCoeff : ‖(t : ℂ) * d * (d - 1)‖ ≤ 1 / (k : ℝ) := betaD_sub_one_bound ht ht₁ hk₀
  let A := deriv (fun u => betaAngle u * T η u) 0
  let B₁ := deriv (fun u => J η u * conj (W g u)) 0
  let B₂ := deriv (fun u => J L u * conj (W η u)) 0
  let B₃ := deriv (fun u => J L u * conj (W L u)) 0
  let c := (t : ℂ) * d * (d - 1)
  rw [hDeriv]
  change ‖A + (t : ℂ) * (B₁ + d * B₂) + c * B₃‖ < (94 / 100) * e
  have hFirst : ‖(t : ℂ) * (B₁ + d * B₂)‖ ≤
      ((31 / 100) * (101 / 200) + (31 / 100) * (1212 / 10000)) * e +
        ((31 / 100) * (12 / 100) + 12 / 100) * e := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) htN).trans ?_
    refine (norm_add_le _ _).trans (add_le_add hB₁ ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hdN).trans hB₂
  have hLast : ‖c * B₃‖ ≤ (275 / 1000) * e := by
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((275 / 1000) * δ) :=
        mul_le_mul hCoeff hB₃ (norm_nonneg _) (by positivity)
      _ = _ := by unfold e δ; ring
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hA hFirst)) hLast)).trans_lt (by linarith)

end

public noncomputable section

/-- The removable angular value of the smooth error at the source endpoint
(u=0), which corresponds to (x=-1). -/
def normalizedBetaSmoothErrorAtZero (t : ℝ) (k : ℕ) : ℝ :=
  -(deriv (angularErrorNumerator t k) 0).im

/-- The smooth error approaches its angular endpoint value from both sides. -/
theorem tendsto_normalizedBetaSmoothError_endpoint {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun u : ℝ => normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u))
      (𝓝[≠] 0) (𝓝 (normalizedBetaSmoothErrorAtZero t k)) := by
  have hd := (angularErrorNumerator_differentiableAt ht ht₁ hk).hasDerivAt
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).neg
  have h := hasDerivAt_div_sin_limit hi (by
    change -(angularErrorNumerator t k 0).im = 0
    rw [angularErrorNumerator_im_zero, neg_zero])
  apply h.congr'
  have hcos : ∀ᶠ u : ℝ in 𝓝[≠] 0, 0 < Real.cos u :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Real.continuous_cos).mem_nhds (by simp))
  have hπ : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [hcos, hπ, self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with u hu huπ hne
  have hsin : Real.sin u ≠ 0 := fun h =>
    hne ((Real.sin_eq_zero_iff_of_lt_of_lt huπ.1 huπ.2).mp h)
  exact (smooth_error_eq_of_sin_ne_zero ht ht₁ hk hsin hu.le).symm

/-- For (n=k+2≥155), the removable smooth error is strictly below
(0.94(1-t)/k) in absolute value. -/
theorem abs_normalizedBetaSmoothErrorAtZero_lt {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) :
    |normalizedBetaSmoothErrorAtZero t k| < (94 / 100) * ((1 - t) / (k : ℝ)) := by
  rw [normalizedBetaSmoothErrorAtZero, abs_neg]
  exact (abs_im_le_norm _).trans_lt (norm_angularErrorNumerator_deriv_le ht ht₁ hk)

private theorem norm_sub_le_of_even_disk_map {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (heven : Function.Even f)
    (hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1)
    {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 54 / 100) :
    ‖f z - f 0‖ ≤ (109 / 100) * ‖z‖ ^ 2 := by
  let a := f 0
  let b := ‖a‖
  let ρ := ‖z‖ ^ 2
  let D (w : ℂ) := 1 - conj a * f w
  let F (w : ℂ) := (f w - a) / D w
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hzB : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith
  have hb : b < 1 := hF 0 h0
  have hD (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : D w ≠ 0 := by
    have h : ‖conj a * f w‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt (hF w hw)
    intro he
    have he' : conj a * f w = 1 := by
      exact (sub_eq_zero.mp (show 1 - conj a * f w = 0 from he)).symm
    rw [he', norm_one] at h
    exact (lt_irrefl _) h
  have hF₀ : F 0 = 0 := by simp [F, a]
  have hFdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (hf.sub_const a).div ((differentiableOn_const (c := (1 : ℂ))).sub (hf.const_mul (conj a))) hD
  have hFmap : MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (F 0) 1) := by
    intro w hw
    rw [hF₀, Metric.mem_closedBall, dist_zero_right]
    unfold F
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hD w hw))]
    have hIdentity : ‖D w‖ ^ 2 - ‖f w - a‖ ^ 2 =
        (1 - b ^ 2) * (1 - ‖f w‖ ^ 2) := by
      simp only [D, b, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re,
        one_im, mul_re, mul_im, conj_re, conj_im]
      ring
    have h₁ : 0 ≤ 1 - b ^ 2 := by
      have hb₀ : 0 ≤ b := norm_nonneg _
      nlinarith
    have h₂ : 0 ≤ 1 - ‖f w‖ ^ 2 := by nlinarith [hF w hw, norm_nonneg (f w)]
    have h := mul_nonneg h₁ h₂
    rw [← hIdentity, sub_nonneg] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hf₀ := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have hneg' : HasDerivAt f (-deriv f 0) 0 := by
    have hAt : HasDerivAt f (deriv f 0) (-(0 : ℂ)) := by simpa only [neg_zero] using hf₀
    have h := hAt.comp (0 : ℂ) (hasDerivAt_neg 0)
    have hFun : (fun x => f (-x)) = f := funext heven
    simpa only [Function.comp_def, neg_zero, hFun, mul_neg, mul_one] using h
  have hfzero : HasDerivAt f 0 0 := by
    have h : -deriv f 0 = deriv f 0 := hneg'.deriv.symm
    have h' : deriv f 0 = 0 := by linear_combination -h / 2
    simpa only [h'] using hf₀
  have hFzero : HasDerivAt F 0 0 := by
    change HasDerivAt ((fun x => f x - a) / fun x => 1 - conj a * f x) 0 0
    simpa only [zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, zero_div] using
      (hfzero.sub_const a).div ((hfzero.const_mul (conj a)).const_sub 1) (hD 0 h0)
  have hsmall : (fun w => F w - F 0) =o[𝓝 (0 : ℂ)] (fun w => ‖w - (0 : ℂ)‖ ^ (1 : ℕ)) := by
    simp only [sub_zero, pow_one]
    apply Asymptotics.isLittleO_norm_right.mpr
    simpa only [zero_add, smul_zero, sub_zero] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hFzero)
  have hS := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hFdiff hFmap hsmall hzB
  have hQ : ‖F z‖ ≤ ρ := by simpa [ρ, hF₀, dist_zero_right] using hS
  have hden : 0 < ‖D z‖ := norm_pos_iff.mpr (hD z hzB)
  have hΔ : ‖f z - a‖ ≤ ρ * ‖D z‖ := by
    unfold F at hQ
    rw [norm_div, div_le_iff₀ hden] at hQ
    exact hQ
  have hA : conj a * a = ((b ^ 2 : ℝ) : ℂ) := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hb₂ : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hden' : ‖D z‖ ≤ (1 - b ^ 2) + b * ‖f z - a‖ := by
    have hEq : D z = (((1 - b ^ 2 : ℝ)) : ℂ) - conj a * (f z - a) := by
      rw [ofReal_sub, ofReal_one, ← hA]
      unfold D
      ring
    rw [hEq]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_mul, norm_conj, norm_real, Real.norm_of_nonneg hb₂])
  have hρ : 0 ≤ ρ := sq_nonneg _
  have hρ' : ρ ≤ 54 / 100 := hz
  have hΔ' : (1 - (54 / 100) * b) * ‖f z - a‖ ≤ ρ * (1 - b ^ 2) := by
    have h := hΔ.trans (mul_le_mul_of_nonneg_left hden' hρ)
    have hρb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ' hb₀) (norm_nonneg (f z - a))
    linarith only [h, hρb]
  have hquad : 1 - b ^ 2 ≤ (109 / 100) * (1 - (54 / 100) * b) := by
    nlinarith only [sq_nonneg (b - (109 / 100 : ℝ) * (54 / 100) / 2)]
  have hbden : 0 < 1 - (54 / 100) * b := by linarith
  apply le_of_mul_le_mul_left _ hbden
  exact hΔ'.trans (by
    convert mul_le_mul_of_nonneg_left hquad hρ using 1
    ring)

private theorem sq_le_nine_fourths_one_sub_cos {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 73 / 100) :
    u ^ 2 ≤ (9 / 4) * (1 - Real.cos u) := by
  have h := Real.sin_ge_sub_cube (x := u / 2) (by positivity)
  have h₀ : 0 ≤ u / 2 := by positivity
  have h₁ : u / 2 ≤ 73 / 200 := by linarith
  have h₂ : (u / 2)^2 ≤ (73 / 200 : ℝ)^2 := by gcongr
  have h₃ : (97 / 100) * (u / 2) ≤ Real.sin (u / 2) := by
    have hcoef : (u / 2)^2 / 6 ≤ 3 / 100 := by linarith only [h₂]
    have hmul := mul_le_mul_of_nonneg_left hcoef h₀
    nlinarith only [h, hmul]
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ (97 / 100) * (u / 2)) h₃ 2
  rw [Real.sin_sq_eq_half_sub] at h₄
  ring_nf at h₄
  nlinarith

/-- A disk bound for an even holomorphic continuation of the smooth error implies
the quadratic estimate needed for the short angular arc. -/
private theorem abs_normalizedBetaSmoothError_sub_endpoint_le_of_disk
    {t u : ℝ} (_ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 73 / 100)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hEven : Function.Even F)
    (hBound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ < (358 / 100) * ((1 - t) / (k : ℝ)))
    (hZero : F 0 = (normalizedBetaSmoothErrorAtZero t k : ℂ))
    (hReal : F (u : ℂ) = ((normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) : ℝ) : ℂ)) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (879 / 100) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  let e := (1 - t) / (k : ℝ)
  let M := (358 / 100) * e
  have he : 0 < e := div_pos (sub_pos.mpr ht₁) (Nat.cast_pos.mpr (by omega))
  have hM : 0 < M := by dsimp [M]; positivity
  let f (z : ℂ) := F z / (M : ℂ)
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := hF.div_const _
  have hfEven : Function.Even f := fun z => by simp only [f, hEven z]
  have hfB : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1 := by
    intro z hz
    rw [show f z = F z / (M : ℂ) from rfl, norm_div, norm_real, Real.norm_of_nonneg hM.le,
      div_lt_one hM]
    exact hBound z hz
  have hU : ‖(u : ℂ)‖ ^ 2 ≤ 54 / 100 := by
    rw [norm_real, Real.norm_of_nonneg hu.le]
    exact (pow_le_pow_left₀ hu.le hu' 2).trans (by norm_num)
  have hs := norm_sub_le_of_even_disk_map hf hfEven hfB hU
  simp only [f, ← sub_div, hZero, hReal, ← ofReal_sub, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hM.le, abs_of_nonneg hu.le] at hs
  have h := (div_le_iff₀ hM).mp hs
  change _ ≤ (879 / 100) * e * (1 - Real.cos u)
  calc
    _ ≤ (109 / 100) * u ^ 2 * M := h
    _ ≤ (109 / 100) * ((9 / 4) * (1 - Real.cos u)) * M := by
      gcongr
      exact sq_le_nine_fourths_one_sub_cos hu.le hu'
    _ ≤ _ := by
      unfold M
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr (Real.cos_le_one u))]

private def complexBetaAngle (z : ℂ) : ℂ := exp (-z * I)

private theorem re_complexBetaAngle_pos {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    0 < (complexBetaAngle z).re := by
  rw [complexBetaAngle, exp_re, mul_im, neg_re, neg_im, I_re, I_im, mul_one, mul_zero, add_zero,
    Real.cos_neg]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm z) hz)))

private theorem conj_complexBetaAngle (u : ℝ) :
    conj (complexBetaAngle (u : ℂ)) = complexBetaAngle (-(u : ℂ)) := by
  simp [complexBetaAngle, ← exp_conj]

private theorem cpow_real_conj_of_re_pos {v : ℂ} (hv : 0 < v.re) (p : ℝ) :
    conj (v ^ (p : ℂ)) = conj v ^ (p : ℂ) := by
  rw [conj_cpow _ _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl hv))), conj_ofReal]

private theorem limitingBetaG_conj (t : ℝ) {v : ℂ} (hv : 0 < v.re) :
    conj (limitingBetaG t v) = limitingBetaG t (conj v) := by
  unfold limitingBetaG
  rw [cpow_real_conj_of_re_pos (by simp; linarith), map_add, map_one]

private theorem normalizedBetaG_conj (t : ℝ) (k : ℕ) {v : ℂ} (hv : 0 < v.re) :
    conj (normalizedBetaG t k v) = normalizedBetaG t k (conj v) := by
  simp only [normalizedBetaG, map_mul, map_inv₀, map_add, map_one, conj_ofReal, map_div₀]
  congr 2
  unfold complexBetaLeft
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  rw [map_mul, conj_ofReal, cpow_real_conj_of_re_pos (by simpa using add_pos hy.1 hv),
    map_add, conj_ofReal]

private theorem normalizedBetaError_conj (t : ℝ) (k : ℕ) {v : ℂ} (hv : 0 < v.re) :
    conj (normalizedBetaError t k v) = normalizedBetaError t k (conj v) := by
  change conj (normalizedBetaG t k v - (betaD t k : ℂ) * limitingBetaG t v) =
    normalizedBetaG t k (conj v) - (betaD t k : ℂ) * limitingBetaG t (conj v)
  rw [map_sub, map_mul, conj_ofReal, normalizedBetaG_conj t k hv, limitingBetaG_conj t hv]

private theorem betaRadialMoment_conj {f : ℂ → ℂ} {w : ℝ → ℝ}
    (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) {r : ℂ} (hr : 0 < r.re) :
    conj (betaRadialMoment f r (fun s => (w s : ℂ))) =
        betaRadialMoment f (conj r) (fun s => (w s : ℂ)) := by
  unfold betaRadialMoment
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  have hpos : 0 < ((s : ℂ) * r).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hs.1 hr
  rw [map_mul, conj_ofReal, hf _ hpos, map_mul, conj_ofReal]

private def complexErrorNumerator (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  let M f w v := betaRadialMoment f (complexBetaAngle v) w
  let J f v := M f (fun _ => 1) v
  let W f v := M f (fun s => 1 - (s : ℂ)) v
  let T f v := M f (fun s => (s : ℂ)) v
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  complexBetaAngle z * T η z + (t : ℂ) * (J η z * W g (-z) + d * J L z * W η (-z)) +
    (t : ℂ) * d * (d - 1) * (J L z * W L (-z))

private theorem complexErrorNumerator_differentiableOn {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (complexErrorNumerator t k) (Metric.ball 0 (Real.pi / 2)) := by
  let M f w v := betaRadialMoment f (complexBetaAngle v) w
  have hM {f : ℂ → ℂ} {B : ℝ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
      (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B) {w : ℝ → ℂ} (hw : Continuous w)
      {z : ℂ} (hz : ‖z‖ < Real.pi / 2) : DifferentiableAt ℂ (M f w) z :=
    ((radial_moment_hasDerivAt hf hB hw (re_complexBetaAngle_pos hz)).2.differentiableAt.comp z
      (by unfold complexBetaAngle; fun_prop))
  intro z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
  have hη {w : ℝ → ℂ} (hw : Continuous w) {v : ℂ} (hv : ‖v‖ < Real.pi / 2) :=
    hM (fun _ hp => differentiableAt_normalizedBetaError ht₁ k hp)
      (fun _ hp => norm_normalizedBetaError_le_eps ht ht₁ hk hp.le) hw hv
  have hL {w : ℝ → ℂ} (hw : Continuous w) {v : ℂ} (hv : ‖v‖ < Real.pi / 2) :=
    hM (fun _ hp => differentiableAt_limitingBetaG t hp)
      (fun _ hp => norm_limitingBetaG_le_one hp.le ht₁) hw hv
  have hg {w : ℝ → ℂ} (hw : Continuous w) {v : ℂ} (hv : ‖v‖ < Real.pi / 2) :=
    hM (fun _ hp => differentiableAt_normalizedBetaG ht₁ k hp)
      (fun _ hp => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk hp.le) hw hv
  have hn : ‖-z‖ < Real.pi / 2 := by rwa [norm_neg]
  have hw : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have h1 : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hA : DifferentiableAt ℂ complexBetaAngle z := by unfold complexBetaAngle; fun_prop
  have hneg : DifferentiableAt ℂ (fun v : ℂ => -v) z := differentiableAt_id.neg
  exact (hA.mul (hη continuous_ofReal hz') |>.add
    (((hη h1 hz').mul ((hg hw hn).comp z hneg)).add
      (((hL h1 hz').const_mul (betaD t k : ℂ)).mul ((hη hw hn).comp z hneg))
      |>.const_mul (t : ℂ)) |>.add
    (((hL h1 hz').mul ((hL hw hn).comp z hneg)).const_mul
      ((t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)))).differentiableWithinAt

private theorem complexErrorNumerator_real {t : ℝ} {k : ℕ} {u : ℝ}
    (hu : 0 < Real.cos u) :
    complexErrorNumerator t k (u : ℂ) = angularErrorNumerator t k u := by
  have hWr {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun s => 1 - (s : ℂ)) =
        conj (betaRadialMoment f (betaAngle u) (fun s => 1 - (s : ℂ))) := by
    have h := betaRadialMoment_conj (w := fun s => 1 - s) hf (r := betaAngle u)
      (by rwa [betaAngle_re])
    rw [show betaAngle u = complexBetaAngle (u : ℂ) from rfl] at h ⊢
    rw [conj_complexBetaAngle] at h
    simpa only [ofReal_sub, ofReal_one] using h.symm
  simp only [complexErrorNumerator, angularErrorNumerator]
  rw [hWr (fun _ => normalizedBetaG_conj t k), hWr (fun _ => normalizedBetaError_conj t k),
    hWr (fun _ => limitingBetaG_conj t)]
  rfl

private theorem complexErrorNumerator_neg_real {t : ℝ} {k : ℕ} {u : ℝ}
    (hu : 0 < Real.cos u) :
    complexErrorNumerator t k (-(u : ℂ)) = conj (complexErrorNumerator t k (u : ℂ)) := by
  have hR : 0 < (complexBetaAngle (u : ℂ)).re := by
    change 0 < (betaAngle u).re
    rwa [betaAngle_re]
  have hR' : 0 < (complexBetaAngle (-(u : ℂ))).re := by
    rw [← conj_complexBetaAngle, conj_re]
    exact hR
  have hI {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      conj (betaRadialMoment f (complexBetaAngle (u : ℂ)) (fun _ => 1)) =
        betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun _ => 1) := by
    simpa only [ofReal_one, conj_complexBetaAngle] using
      betaRadialMoment_conj (w := fun _ => 1) hf hR
  have hT {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      conj (betaRadialMoment f (complexBetaAngle (u : ℂ)) (fun s => (s : ℂ))) =
        betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun s => (s : ℂ)) := by
    simpa only [conj_complexBetaAngle] using betaRadialMoment_conj (w := fun s => s) hf hR
  have hW {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      conj (betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun s => 1 - (s : ℂ))) =
        betaRadialMoment f (complexBetaAngle (u : ℂ)) (fun s => 1 - (s : ℂ)) := by
    have h := betaRadialMoment_conj (w := fun s => 1 - s) hf hR'
    rw [← conj_complexBetaAngle, conj_conj] at h
    simpa only [ofReal_sub, ofReal_one, conj_complexBetaAngle] using h
  simp only [complexErrorNumerator, neg_neg, map_add, map_mul, map_sub, map_one, conj_ofReal,
    conj_complexBetaAngle, hI (fun _ => normalizedBetaError_conj t k), hI (fun _ => limitingBetaG_conj t),
    hT (fun _ => normalizedBetaError_conj t k), hW (fun _ => normalizedBetaG_conj t k),
    hW (fun _ => normalizedBetaError_conj t k), hW (fun _ => limitingBetaG_conj t)]

private def oddErrorNumerator (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  I / 2 * (complexErrorNumerator t k z - complexErrorNumerator t k (-z))

/-- The even holomorphic continuation of the smooth error near the unit disk. -/
def complexSmoothError (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  dslope (oddErrorNumerator t k) 0 z / dslope Complex.sin 0 z

private theorem sin_ne_zero_of_norm_lt_pi {z : ℂ} (hz : ‖z‖ < Real.pi) (hne : z ≠ 0) :
    Complex.sin z ≠ 0 := by
  intro hsin
  obtain ⟨m, hEq⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hm : m ≠ 0 := by rintro rfl; exact hne (by simpa using hEq)
  have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hs : Real.pi ≤ ‖z‖ := by
    rw [hEq, ← ofReal_intCast, norm_mul, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    exact (le_mul_of_one_le_left Real.pi_pos.le habs)
  exact (not_lt_of_ge hs) hz

private theorem differentiableOn_dslope_div_sin {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (Real.pi / 2))) :
    DifferentiableOn ℂ (fun z => dslope f 0 z / dslope Complex.sin 0 z)
      (Metric.ball 0 (Real.pi / 2)) := by
  let U : Set ℂ := Metric.ball 0 (Real.pi / 2)
  have hU : U ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ Real.pi_div_two_pos
  refine ((Complex.differentiableOn_dslope hU).mpr hf).div
    ((Complex.differentiableOn_dslope hU).mpr Complex.differentiable_sin.differentiableOn) ?_
  intro z hz
  by_cases hne : z = 0
  · simp [hne, dslope_same]
  · have hs := sin_ne_zero_of_norm_lt_pi
        (lt_trans (by simpa [U, Metric.mem_ball] using hz : ‖z‖ < Real.pi / 2)
          (by linarith [Real.pi_pos])) hne
    simp [dslope_of_ne _ hne, slope, hne, hs]

private theorem dslope_div_sin_eq_quotient (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    dslope f 0 z / dslope Complex.sin 0 z = (f z - f 0) / Complex.sin z := by
  simp only [dslope_of_ne _ hz, slope, sub_zero, Complex.sin_zero, smul_eq_mul, vsub_eq_sub]
  by_cases hs : Complex.sin z = 0
  · simp [hs]
  · field_simp

private theorem complexSmoothError_differentiableOn {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (complexSmoothError t k) (Metric.ball 0 (Real.pi / 2)) := by
  have hN := complexErrorNumerator_differentiableOn ht ht₁ hk
  have hNeg : MapsTo (fun z : ℂ => -z) (Metric.ball 0 (Real.pi / 2))
      (Metric.ball 0 (Real.pi / 2)) := by
    intro z hz
    simpa [Metric.mem_ball] using hz
  exact differentiableOn_dslope_div_sin
    ((hN.sub (hN.comp differentiable_neg.differentiableOn hNeg)).const_mul (I / 2))

private theorem complexSmoothError_eq_quotient (t : ℝ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    complexSmoothError t k z = oddErrorNumerator t k z / Complex.sin z := by
  unfold complexSmoothError
  rw [dslope_div_sin_eq_quotient _ hz]
  simp [oddErrorNumerator, neg_zero]

private theorem complexSmoothError_even (t : ℝ) (k : ℕ) : Function.Even (complexSmoothError t k) := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  rw [complexSmoothError_eq_quotient t k (neg_ne_zero.mpr hz), complexSmoothError_eq_quotient t k hz,
    Complex.sin_neg, oddErrorNumerator, oddErrorNumerator, neg_neg, ← neg_sub (complexErrorNumerator t k z),
    mul_neg, neg_div_neg_eq]

private theorem complexSmoothError_real {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hne : u ≠ 0) (hsin : Real.sin u ≠ 0) (hcos : 0 < Real.cos u) :
    complexSmoothError t k (u : ℂ) = ((normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) : ℝ) : ℂ) := by
  rw [complexSmoothError_eq_quotient t k (ofReal_ne_zero.mpr hne), oddErrorNumerator,
    complexErrorNumerator_neg_real hcos, complexErrorNumerator_real hcos,
    ← ofReal_sin, smooth_error_eq_of_sin_ne_zero ht ht₁ hk hsin hcos.le]
  change _ / _ = ((-(angularErrorNumerator t k u).im / Real.sin u : ℝ) : ℂ)
  rw [ofReal_div]
  congr 1
  apply Complex.ext
  all_goals simp [mul_re, mul_im, sub_re, sub_im]
  all_goals ring

private theorem complexSmoothError_zero {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    complexSmoothError t k 0 = (normalizedBetaSmoothErrorAtZero t k : ℂ) := by
  have hF := (complexSmoothError_differentiableOn ht ht₁ hk).differentiableAt
    (Metric.ball_mem_nhds 0 Real.pi_div_two_pos)
  have hAt : ContinuousAt (fun u : ℝ => complexSmoothError t k (u : ℂ)) 0 := by
    apply ContinuousAt.comp_of_eq hF.continuousAt continuous_ofReal.continuousAt
    simp
  have h₁ := hAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have h₂ := (continuous_ofReal.tendsto (normalizedBetaSmoothErrorAtZero t k)).comp
    (tendsto_normalizedBetaSmoothError_endpoint ht ht₁ hk)
  refine tendsto_nhds_unique (by simpa using h₁) (h₂.congr' ?_)
  have hcos : ∀ᶠ u : ℝ in 𝓝[≠] 0, 0 < Real.cos u :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Real.continuous_cos).mem_nhds (by simp))
  have hπ : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [hcos, hπ, self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with u hc hπ hne
  have hsin : Real.sin u ≠ 0 := fun h => hne ((Real.sin_eq_zero_iff_of_lt_of_lt hπ.1 hπ.2).mp h)
  exact (complexSmoothError_real ht ht₁ hk hne hsin hc).symm

private theorem complexBetaAngle_disk_geometry {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexBetaAngle z‖ ≤ 11 / 4 ∧ ‖complexBetaAngle z‖ / 2 ≤ (complexBetaAngle z).re := by
  have hnorm : ‖complexBetaAngle z‖ = Real.exp z.im := by
    rw [complexBetaAngle, norm_exp]
    simp [mul_re]
  have hre : (complexBetaAngle z).re = Real.exp z.im * Real.cos z.re := by
    rw [complexBetaAngle, exp_re]
    simp [mul_re, mul_im]
  rw [hnorm, hre]
  constructor
  · exact ((Real.exp_le_exp.mpr ((im_le_norm z).trans hz)).trans Real.exp_one_lt_d9.le).trans
      (by norm_num)
  · have hsq : z.re ^ 2 ≤ 1 := by
      have h := abs_re_le_norm z |>.trans hz
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.re) h 2
    have hcos := Real.one_sub_sq_div_two_le_cos (x := z.re)
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.cos z.re by linarith)
      (Real.exp_pos z.im).le]

private theorem radial_disk_geometry {r : ℂ} (hr : ‖r‖ ≤ 11 / 4) (hre : ‖r‖ / 2 ≤ r.re)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) * r‖ ≤ (11 / 4) * s ∧ ‖(s : ℂ) * r‖ / 2 ≤ ((s : ℂ) * r).re := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs]
  exact ⟨(mul_le_mul_of_nonneg_left hr hs).trans_eq (mul_comm _ _), by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith only [mul_le_mul_of_nonneg_left hre hs]⟩

private theorem norm_normalizedBetaError_disk {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {R : ℂ} (hR : ‖R‖ ≤ 11 / 4) (hRe : ‖R‖ / 2 ≤ R.re) :
    ‖normalizedBetaError t k R‖ ≤ (5 / 6) * ((1 - t) / (k : ℝ)) := by
  have hR₀ : 0 ≤ R.re := (by positivity : 0 ≤ ‖R‖ / 2).trans hRe
  have hden : 0 < ‖1 + R‖ := norm_pos_iff.mpr
    (slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith))))
  have hsq : ‖1 + R‖ ^ 2 = 1 + 2 * R.re + ‖R‖ ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, zero_add]
    ring
  have hratio : ‖R‖ / ‖1 + R‖ ≤ 5 / 6 := by
    rw [div_le_iff₀ hden]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, hsq]
    nlinarith only [hR, hRe, norm_nonneg R,
      mul_le_mul_of_nonneg_right hR (norm_nonneg R)]
  exact (norm_normalizedBetaError_le ht ht₁ hk hR₀).trans
    ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (mul_comm _ _))

private def diskProfileDeviation (s : ℝ) : ℝ := (11 / 4) * s - (121 / 152) * s ^ 2

private theorem norm_limitingBetaG_sub_one_disk {t : ℝ} (ht₁ : t < 1) {R : ℂ} {s : ℝ}
    (hR : ‖R‖ ≤ (11 / 4) * s) (hRe : ‖R‖ / 2 ≤ R.re) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖limitingBetaG t R - 1‖ ≤ (1 - t) * diskProfileDeviation s := by
  have hRe₀ : 0 ≤ R.re := (by positivity : 0 ≤ ‖R‖ / 2).trans hRe
  let L (a : ℝ) := limitingBetaG (t - 1) ((a : ℂ) * R)
  let f (a : ℝ) := (1 + (a : ℂ) * R) ^ ((t - 1 : ℝ) : ℂ)
  have hF (a : ℝ) (ha : a ∈ uIcc 0 1) :
      HasDerivAt f (((t - 1 : ℝ) : ℂ) * R * L a) a :=
    radial_cpow_hasDerivAt (.inl hRe₀) (t - 1) ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha).1)
  have hL : ContinuousOn L (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_limitingBetaG (.inl hRe₀) _
  have hInt := integral_eq_sub_of_hasDerivAt hF
    ((hL.const_mul (((t - 1 : ℝ) : ℂ) * R)).intervalIntegrable)
  have hEq : (∫ a : ℝ in 0..1, ((t - 1 : ℝ) : ℂ) * R * L a) =
      limitingBetaG t R - 1 := by
    simpa [f, limitingBetaG] using hInt
  rw [← hEq]
  let A (a : ℝ) := (1 - t) * (((11 / 4) * s) - a * ((121 / 76) * s ^ 2))
  have hA : Continuous A := by unfold A; fun_prop
  have hNorm : ‖∫ a : ℝ in 0..1, ((t - 1 : ℝ) : ℂ) * R * L a‖ ≤ ∫ a in (0 : ℝ)..1, A a := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (hA.intervalIntegrable 0 1)
    apply Eventually.of_forall
    intro a ha
    have ha₀ := ha.1.le
    have hbase : 1 + a * ‖R‖ / 2 ≤ ‖1 + (a : ℂ) * R‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      linarith only [mul_le_mul_of_nonneg_left hRe ha₀]
    have hbase₀ : 0 < 1 + a * ‖R‖ / 2 := by positivity
    have hbase₁ : (1 : ℝ) ≤ ‖1 + (a : ℂ) * R‖ :=
      (by linarith [mul_nonneg ha₀ (norm_nonneg R)] : 1 ≤ 1 + a * ‖R‖ / 2).trans hbase
    have hLnorm : ‖L a‖ ≤ 1 / (1 + a * ‖R‖ / 2) := by
      unfold L limitingBetaG
      rw [norm_cpow_real]
      calc
        _ ≤ ‖1 + (a : ℂ) * R‖ ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase₁ (by linarith)
        _ = 1 / ‖1 + (a : ℂ) * R‖ := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hbase₀ hbase
    have hs₀ := hs.1
    have hMono : ‖R‖ / (1 + a * ‖R‖ / 2) ≤ ((11 / 4) * s) / (1 + a * ((11 / 4) * s) / 2) := by
      rw [div_le_div_iff₀ hbase₀ (by positivity)]
      linarith only [hR]
    let b := (11 / 8) * s
    have hb : 0 ≤ b := by unfold b; positivity [hs.1]
    have hden : 0 < 1 + a * b := by positivity
    have hLinear : 1 / (1 + a * b) ≤ 1 - a * b / (1 + 11 / 8) := by
      rw [div_le_iff₀ hden]
      have hab : a * b ≤ 11 / 8 := by
        have hb' : b ≤ 11 / 8 := by dsimp [b]; linarith [hs.2]
        exact (mul_le_of_le_one_left hb ha.2).trans hb'
      have hprod := mul_nonneg (mul_nonneg ha₀ hb) (sub_nonneg.mpr hab)
      calc
        1 ≤ 1 + (a * b * (11 / 8 - a * b)) / (19 / 8) :=
          le_add_of_nonneg_right (div_nonneg hprod (by norm_num))
        _ = _ := by ring
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht₁), neg_sub]
    calc
      _ ≤ (1 - t) * (‖R‖ * (1 / (1 + a * ‖R‖ / 2))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLnorm (norm_nonneg R))
          (sub_nonneg.mpr ht₁.le)
      _ ≤ (1 - t) * (((11 / 4) * s) / (1 + a * ((11 / 4) * s) / 2)) := by
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_left hMono (sub_nonneg.mpr ht₁.le)
      _ ≤ (1 - t) * (((11 / 4) * s) * (1 - a * b / (1 + 11 / 8))) := by
        rw [show 1 + a * ((11 / 4) * s) / 2 = 1 + a * b by unfold b; ring, ← mul_one_div]
        gcongr
      _ = A a := by unfold A b; ring
  have hAeq : (∫ a : ℝ in 0..1, A a) = (1 - t) * diskProfileDeviation s := by
    unfold A diskProfileDeviation
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    · congr 1
      norm_num
      ring
    · exact continuous_const.intervalIntegrable 0 1
    · exact (continuous_id.mul_const _).intervalIntegrable 0 1
  exact hNorm.trans_eq hAeq

private theorem norm_sin_ge_on_unit_sphere {z : ℂ} (hz : ‖z‖ = 1) :
    (82 / 100 : ℝ) ≤ ‖Complex.sin z‖ := by
  have h := Complex.sin_bound hz.le
  rw [hz] at h
  have h₁ := norm_sub_norm_le z (z ^ 3 / 6)
  rw [hz, norm_div, norm_pow, hz] at h₁
  norm_num at h₁
  have h₂ := norm_sub_norm_le (z - z ^ 3 / 6) (Complex.sin z)
  rw [norm_sub_rev (z - z ^ 3 / 6) (Complex.sin z)] at h₂
  linarith

private theorem diskProfileDeviation_integrals :
    (∫ s in (0 : ℝ)..1, diskProfileDeviation s) = 11 / 8 - 121 / 456 ∧
    (∫ s in (0 : ℝ)..1, (1 - s) * diskProfileDeviation s) = 11 / 24 - 121 / 1824 := by
  have hId : IntervalIntegrable (fun s : ℝ => s) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hSq : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hCube : IntervalIntegrable (fun s : ℝ => s ^ 3) volume 0 1 :=
    (continuous_id.pow 3).intervalIntegrable _ _
  constructor
  · unfold diskProfileDeviation
    rw [intervalIntegral.integral_sub (hId.const_mul _) (hSq.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  · simp only [diskProfileDeviation, show ∀ s : ℝ, (1 - s) * ((11 / 4) * s - (121 / 152) * s^2) =
        (11 / 4) * (s - s^2) - (121 / 152) * (s^2 - s^3) by intro s; ring]
    rw [intervalIntegral.integral_sub ((hId.sub hSq).const_mul _) ((hSq.sub hCube).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hId hSq, intervalIntegral.integral_sub hSq hCube,
      integral_id, integral_pow, integral_pow]
    norm_num

private theorem integral_one_sub_unit : (∫ s : ℝ in 0..1, 1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_id]
  · norm_num
  · exact continuous_const.intervalIntegrable 0 1
  · exact continuous_id.intervalIntegrable 0 1

private theorem norm_limiting_product_disk {t : ℝ} (ht₁ : t < 1) {r q : ℂ}
    (hr : ‖r‖ ≤ 11 / 4) (hr' : ‖r‖ / 2 ≤ r.re)
    (hq : ‖q‖ ≤ 11 / 4) (hq' : ‖q‖ / 2 ≤ q.re) :
    let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
    let W := betaRadialMoment (limitingBetaG t) q (fun s => 1 - (s : ℂ))
    ‖J‖ ≤ 1 ∧ ‖W‖ ≤ 1 / 2 ∧
      ‖J * W - (1 / 2 : ℂ)‖ ≤ (55 / 48 - 121 / 608) * (1 - t) := by
  dsimp only
  let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
  let W := betaRadialMoment (limitingBetaG t) q (fun s => 1 - (s : ℂ))
  let w (s : ℝ) := 1 - s
  have hw : Continuous w := continuous_const.sub continuous_id
  have hw₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ w s := sub_nonneg.mpr hs.2
  have h₀ {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) : 0 ≤ v.re := (by positivity : 0 ≤ ‖v‖ / 2).trans hv
  have hV {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖limitingBetaG t ((s : ℂ) * v)‖ ≤ 1 :=
    norm_limitingBetaG_le_one (radial_re_nonneg (h₀ hv) hs.1) ht₁
  have hJ : ‖J‖ ≤ 1 := by
    simpa [J] using norm_radial_moment_le (w := fun _ => 1) (B := fun _ => 1)
      continuous_const continuous_const (by simp) (hV hr')
  have hW : ‖W‖ ≤ 1 / 2 := by
    have h := norm_radial_moment_le (B := fun _ => 1) hw continuous_const hw₀ (hV hq')
    simpa only [W, w, ofReal_sub, ofReal_one, mul_one, integral_one_sub_unit] using h
  have hC : Continuous (fun s => (1 - t) * diskProfileDeviation s) := by
    unfold diskProfileDeviation
    fun_prop
  have hpoint {v : ℂ} (hv : ‖v‖ ≤ 11 / 4) (hv' : ‖v‖ / 2 ≤ v.re)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖limitingBetaG t ((s : ℂ) * v) - 1‖ ≤ (1 - t) * diskProfileDeviation s :=
    let h := radial_disk_geometry hv hv' hs.1
    norm_limitingBetaG_sub_one_disk ht₁ h.1 h.2 hs
  have hSub {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) {b : ℝ → ℝ} (hb : Continuous b) :
      betaRadialMoment (fun z => limitingBetaG t z - 1) v (fun s => (b s : ℂ)) =
        betaRadialMoment (limitingBetaG t) v (fun s => (b s : ℂ)) -
          ((∫ s : ℝ in 0..1, b s : ℝ) : ℂ) := by
    have hbC : Continuous (fun s : ℝ => (b s : ℂ)) := continuous_ofReal.comp hb
    have hL := continuousOn_limitingBetaG (.inl (h₀ hv)) t
    rw [← uIcc_of_le zero_le_one] at hL
    unfold betaRadialMoment
    simp only [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_ofReal]
    · exact (hbC.continuousOn.mul hL).intervalIntegrable
    · exact hbC.intervalIntegrable 0 1
  have hJ' : ‖J - 1‖ ≤ (1 - t) * (11 / 8 - 121 / 456) := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := r)
      (w := fun _ => 1) continuous_const hC (by simp) (hpoint hr hr')
    rw [hSub hr' continuous_const] at h
    simpa [J, intervalIntegral.integral_const_mul, diskProfileDeviation_integrals.1] using h
  have hW' : ‖W - (1 / 2 : ℂ)‖ ≤ (1 - t) * (11 / 24 - 121 / 1824) := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := q)
      hw hC hw₀ (hpoint hq hq')
    rw [hSub hq' hw] at h
    simp only [w, ofReal_sub, ofReal_one, integral_one_sub_unit,
      show ∀ s : ℝ, (1 - s) * ((1 - t) * diskProfileDeviation s) =
        (1 - t) * ((1 - s) * diskProfileDeviation s) by intro s; ring,
      intervalIntegral.integral_const_mul, diskProfileDeviation_integrals.2, ofReal_div] at h
    exact h
  refine ⟨hJ, hW, ?_⟩
  change ‖J * W - (1 / 2 : ℂ)‖ ≤ _
  rw [show J * W - (1 / 2 : ℂ) = (J - 1) * W + (W - 1 / 2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ ((1 - t) * (11 / 8 - 121 / 456)) * (1 / 2) +
        (1 - t) * (11 / 24 - 121 / 1824) :=
      add_le_add (mul_le_mul hJ' hW (norm_nonneg _) ((norm_nonneg _).trans hJ')) hW'
    _ = _ := by ring

private theorem norm_disk_centered_numerator {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let c := (t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)
    ‖complexErrorNumerator t k z - c * (1 / 2)‖ ≤
      ((5 / 6) * (11 / 8 + 101 / 200 + 1 / 2) + (55 / 48 - 121 / 608)) *
        ((1 - t) / (k : ℝ)) := by
  dsimp only
  let e := (1 - t) / (k : ℝ)
  let r := complexBetaAngle z
  let q := complexBetaAngle (-z)
  let η := normalizedBetaError t k
  let L := limitingBetaG t
  let g := normalizedBetaG t k
  let d : ℂ := betaD t k
  let c := (t : ℂ) * d * (d - 1)
  let J f := betaRadialMoment f r (fun _ => 1)
  let W f := betaRadialMoment f q (fun s => 1 - (s : ℂ))
  let T f := betaRadialMoment f r (fun s => (s : ℂ))
  have hR := complexBetaAngle_disk_geometry hz
  have hQ := complexBetaAngle_disk_geometry (z := -z) (by rwa [norm_neg])
  have hk₀ : 0 < k := by omega
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < e := by dsimp [e]; positivity
  have heSmall : e < 1 / 100 := by
    unfold e
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hη {v : ℂ} (hv : ‖v‖ ≤ 11 / 4) (hv' : ‖v‖ / 2 ≤ v.re)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖η ((s : ℂ) * v)‖ ≤ (5 / 6) * e := by
    have h := radial_disk_geometry hv hv' hs.1
    exact norm_normalizedBetaError_disk ht ht₁ hk₀ (h.1.trans (by linarith [hs.2])) h.2
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖g ((s : ℂ) * q)‖ ≤ 101 / 100 := by
    have hq : 0 ≤ q.re :=
      (by positivity : 0 ≤ ‖q‖ / 2).trans hQ.2
    exact (norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀
      (radial_re_nonneg hq hs.1)).trans (by linarith)
  have hJη : ‖J η‖ ≤ (5 / 6) * e := by
    simpa [J] using norm_radial_moment_le (w := fun _ => 1) (B := fun _ => (5 / 6) * e)
      continuous_const continuous_const (by simp) (hη hR.1 hR.2)
  have hW {f : ℂ → ℂ} {M : ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) 1, ‖f ((s : ℂ) * q)‖ ≤ M) :
      ‖W f‖ ≤ M / 2 := by
    have h := norm_radial_moment_le (w := fun s => 1 - s) (B := fun _ => M)
      (continuous_const.sub continuous_id) continuous_const (fun _ hs => sub_nonneg.mpr hs.2) hf
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h
    simp only [ofReal_sub, ofReal_one] at h
    exact h.trans_eq (by ring)
  have hWη : ‖W η‖ ≤ ((5 / 6) * e) / 2 := hW (hη hQ.1 hQ.2)
  have hWg : ‖W g‖ ≤ 101 / 200 := (hW hG).trans (by norm_num)
  have hTη : ‖T η‖ ≤ ((5 / 6) * e) / 2 := by
    have h := norm_radial_moment_le (w := id) (B := fun _ => (5 / 6) * e)
      continuous_id continuous_const (fun _ hs => hs.1) (hη hR.1 hR.2)
    change ‖T η‖ ≤ ∫ s : ℝ in 0..1, s * ((5 / 6) * e) at h
    rw [intervalIntegral.integral_mul_const, integral_id] at h
    exact h.trans_eq (by norm_num; ring)
  have hL := norm_limiting_product_disk ht₁ hR.1 hR.2 hQ.1 hQ.2
  have hJL : ‖J L‖ ≤ 1 := hL.1
  have htN : ‖(t : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg ht.le]; exact ht₁.le
  have hdN : ‖d‖ ≤ 1 := by
    dsimp only [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hCoeff : ‖c‖ ≤ 1 / (k : ℝ) := betaD_sub_one_bound ht ht₁ hk₀
  have hA : ‖r * T η‖ ≤ (11 / 8) * ((5 / 6) * e) := by
    rw [norm_mul]
    calc
      _ ≤ (11 / 4) * (((5 / 6) * e) / 2) :=
        mul_le_mul hR.1 hTη (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hB : ‖(t : ℂ) * (J η * W g + d * J L * W η)‖ ≤
      (101 / 200 + 1 / 2) * ((5 / 6) * e) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) htN).trans ((norm_add_le _ _).trans ?_)
    simp only [norm_mul]
    calc
      _ ≤ ((5 / 6) * e) * (101 / 200) + 1 * 1 * (((5 / 6) * e) / 2) := by gcongr
      _ = _ := by ring
  have hC : ‖c * (J L * W L - 1 / 2)‖ ≤ (55 / 48 - 121 / 608) * e := by
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((55 / 48 - 121 / 608) * (1 - t)) :=
        mul_le_mul hCoeff hL.2.2 (norm_nonneg _) (by positivity)
      _ = _ := by unfold e; ring
  have hEq : complexErrorNumerator t k z - c * (1 / 2) =
      r * T η + (t : ℂ) * (J η * W g + d * J L * W η) + c * (J L * W L - 1 / 2) := by
    simp only [complexErrorNumerator, r, q, J, W, T, η, L, g, d, c]
    ring
  rw [hEq]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)).trans_eq (by unfold e; ring)

private theorem norm_complexSmoothError_on_unit_sphere {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖complexSmoothError t k z‖ ≤ (3579 / 1000) * ((1 - t) / (k : ℝ)) := by
  let e := (1 - t) / (k : ℝ)
  let M : ℝ := ((5 / 6) * (11 / 8 + 101 / 200 + 1 / 2) + (55 / 48 - 121 / 608))
  let C := (t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1) * (1 / 2)
  let N := complexErrorNumerator t k
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  have hsin := norm_sin_ge_on_unit_sphere hz
  have hPlus : ‖N z - C‖ ≤ M * e := norm_disk_centered_numerator ht ht₁ hk hz.le
  have hMinus : ‖N (-z) - C‖ ≤ M * e :=
    norm_disk_centered_numerator ht ht₁ hk (by rw [norm_neg]; exact hz.le)
  have hN : ‖oddErrorNumerator t k z‖ ≤ M * e := by
    unfold oddErrorNumerator
    change ‖I / 2 * (N z - N (-z))‖ ≤ _
    have hHalf : ‖I / (2 : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [norm_div, norm_I]
      norm_num
    rw [show N z - N (-z) = (N z - C) - (N (-z) - C) by ring, norm_mul, hHalf]
    calc
      _ ≤ (1 / 2 : ℝ) * (M * e + M * e) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hPlus hMinus)) (by norm_num)
      _ = _ := by ring
  rw [complexSmoothError_eq_quotient t k hne, norm_div, div_le_iff₀ (by linarith)]
  refine hN.trans ?_
  have he : 0 ≤ e := by unfold e; positivity
  calc
    M * e ≤ (3579 / 1000) * e * (82 / 100) := by dsimp [M]; nlinarith only [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by positivity)

/-- The even holomorphic smooth error is bounded by `3.58 ε` on the unit disk. -/
theorem norm_complexSmoothError_lt {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖complexSmoothError t k z‖ < (358 / 100) * ((1 - t) / (k : ℝ)) := by
  have hk₀ : 0 < k := by omega
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hd := (complexSmoothError_differentiableOn ht ht₁ hk₀).mono
    (Metric.closedBall_subset_ball (x := (0 : ℂ)) hπ)
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hd.diffContOnCl_ball subset_rfl)
    (C := (3579 / 1000) * ((1 - t) / (k : ℝ)))
    (fun w hw => norm_complexSmoothError_on_unit_sphere ht ht₁ hk (by
      have h := Metric.frontier_ball_subset_sphere hw
      simpa [Metric.mem_sphere] using h)) (subset_closure hz)
  exact hm.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (by positivity))

/-- The short-arc difference from the removable endpoint is at most
`8.79 ε (1-cos u)`. -/
theorem abs_normalizedBetaSmoothError_sub_endpoint_le
    {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 73 / 100) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (879 / 100) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  have hk₀ : 0 < k := by omega
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : Real.sin u ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu (by linarith)).ne'
  exact abs_normalizedBetaSmoothError_sub_endpoint_le_of_disk ht ht₁ hk hu hu'
    ((complexSmoothError_differentiableOn ht ht₁ hk₀).mono
      (Metric.ball_subset_ball hπ.le))
    (complexSmoothError_even t k) (fun _ hz => norm_complexSmoothError_lt ht ht₁ hk hz)
    (complexSmoothError_zero ht ht₁ hk₀)
    (complexSmoothError_real ht ht₁ hk₀ hu.ne' hsin hcos)

/-- The two right beta moments at the complex angle, with weights (1) and (1-s). -/
def complexBetaOscillatoryH (t : ℝ) (k : ℕ) (z : ℂ) : ℂ × ℂ :=
  let r := complexBetaAngle z
  (normalizedBetaHRadial t k r (fun _ => 1),
    normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ)))

/-- The cross coefficient continued by evaluating the conjugated factors at (-z). -/
def complexBetaOscillatoryK (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  let q := complexBetaAngle (-z)
  let H := complexBetaOscillatoryH t k z
  H.1 * (1 + (t : ℂ) * normalizedBetaGRadial t k q (fun s => 1 - (s : ℂ))) -
    H.2 * (1 + (t : ℂ) * normalizedBetaGRadial t k q (fun _ => 1))

/-- The removable quotient of the centered cross coefficient by `sin z`. -/
def complexBetaOscillatoryL (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  dslope (complexBetaOscillatoryK t k) 0 z / dslope Complex.sin 0 z

private def betaQuadraticNumerator (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((complexBetaOscillatoryH t k z).1 * (complexBetaOscillatoryH t k (-z)).2 -
    (complexBetaOscillatoryH t k (-z)).1 * (complexBetaOscillatoryH t k z).2) / (2 * I)

/-- The removable imaginary-part quotient of the quadratic right beta term. -/
def complexBetaOscillatoryJ (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  dslope (betaQuadraticNumerator t k) 0 z / dslope Complex.sin 0 z

private theorem norm_normalizedBetaH_le_of_denominator {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) (k : ℕ) {r : ℂ} {B : ℝ} (hB : 0 < B) (hB₁ : B ≤ 1)
    (hden : ∀ y ∈ Icc (0 : ℝ) 1, B ≤ ‖1 + r * (y : ℂ)‖) :
    ‖normalizedBetaH t k r‖ ≤ 1 / B ^ 2 := by
  let w (y : ℝ) := y ^ k * (1 - y) ^ t
  let M := realBetaIntegral ((k : ℝ) + 1) (1 + t)
  have hM : 0 < M := by
    unfold M
    rw [realBetaIntegral_eq_gamma (by positivity) (by positivity)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))
  have hmass : (∫ y : ℝ in 0..1, w y) = M := by
    simp [w, M, realBetaIntegral, Real.rpow_natCast, add_comm 1 t]
  have hw : Continuous w :=
    (continuous_id.pow k).mul ((Real.continuous_rpow_const ht.le).comp
      (continuous_const.sub continuous_id))
  have hI : ‖complexBetaRight t k r‖ ≤ M * (1 / B) := by
    unfold complexBetaRight
    rw [← hmass, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((hw.mul continuous_const).intervalIntegrable 0 1)
    apply Filter.Eventually.of_forall
    intro y hy
    have hw₀ : 0 ≤ w y :=
      mul_nonneg (pow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
    change ‖(w y : ℂ) * (1 + r * (y : ℂ)) ^ ((-t : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_of_nonneg hw₀, norm_cpow_real]
    apply mul_le_mul_of_nonneg_left _ hw₀
    calc
      _ ≤ B ^ (-t) := Real.rpow_le_rpow_of_nonpos hB (hden y ⟨hy.1.le, hy.2⟩) (by linarith)
      _ ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB hB₁ (by linarith)
      _ = 1 / B := by rw [Real.rpow_neg_one, one_div]
  have hb : B ≤ ‖1 + r‖ := by simpa using hden 1 ⟨zero_le_one, le_rfl⟩
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  unfold normalizedBetaH
  change ‖(betaD t k : ℂ) * (1 + r)⁻¹ * (complexBetaRight t k r / (M : ℂ))‖ ≤ _
  rw [norm_mul, norm_mul, norm_inv, norm_div, norm_real, norm_real,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg hM.le]
  calc
    _ ≤ 1 * B⁻¹ * ((M * (1 / B)) / M) := by
      gcongr
    _ = _ := by field_simp

private theorem norm_normalizedBetaH_le_one {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) {r : ℂ} (hr : 0 ≤ r.re) : ‖normalizedBetaH t k r‖ ≤ 1 := by
  simpa using norm_normalizedBetaH_le_of_denominator ht ht₁ k zero_lt_one le_rfl
    (r := r) (fun y hy => by
      have h := re_le_norm (1 + r * (y : ℂ))
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at h
      exact (le_add_of_nonneg_right (mul_nonneg hr hy.1)).trans h)

private theorem norm_betaHRadial_le {t : ℝ} (ht : 0 < t) (k : ℕ) {r : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ s ∈ Icc (0 : ℝ) 1, ‖normalizedBetaH t k ((s : ℂ) * r)‖ ≤ B) :
    ‖normalizedBetaHRadial t k r (fun _ => 1)‖ ≤ B ∧
    ‖normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))‖ ≤ B / ((k : ℝ) + 2) := by
  let n : ℝ := (k : ℝ) + 2
  let p : ℝ := (k : ℝ) + 1 + t
  have hn : 0 < n := by unfold n; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hnp : n ≤ p + 1 := by dsimp [n, p]; linarith
  have hI : (∫ s : ℝ in 0..1, s ^ p) = 1 / (p + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < p)),
      Real.zero_rpow (by dsimp [p]; positivity : p + 1 ≠ 0), Real.one_rpow, sub_zero]
  have hW : (∫ s : ℝ in 0..1, (1 - s) * s ^ p) = 1 / (p + 1) - 1 / (p + 2) := by
    simp_rw [sub_mul, one_mul]
    have heq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : s ^ p - s * s ^ p = s ^ p - s ^ (p + 1) := by
      rw [Real.rpow_add_one hs.1.ne', mul_comm s]
    rw [integral_congr_Ioo_of_le zero_le_one heq, intervalIntegral.integral_sub
      ((Real.continuous_rpow_const hp).intervalIntegrable 0 1)
      ((Real.continuous_rpow_const (by positivity : 0 ≤ p + 1)).intervalIntegrable 0 1), hI,
      integral_rpow (Or.inl (by linarith : -1 < p + 1)),
      Real.zero_rpow (by positivity : p + 1 + 1 ≠ 0), Real.one_rpow, sub_zero]
    ring
  have hBound {w : ℝ → ℝ} (hw : Continuous w) (hw₀ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s) :
      ‖normalizedBetaHRadial t k r (fun s => (w s : ℂ))‖ ≤
        n * ((∫ s : ℝ in 0..1, w s * s ^ p) * B) := by
    have h := norm_radial_moment_le (r := r) (w := fun s => w s * s ^ p)
      (B := fun _ => B) (hw.mul (Real.continuous_rpow_const hp)) continuous_const
      (fun s hs => mul_nonneg (hw₀ s hs) (Real.rpow_nonneg hs.1 _)) hh
    rw [intervalIntegral.integral_mul_const] at h
    have hC : ((k : ℂ) + 2) = (n : ℂ) := by simp [n]
    simpa only [normalizedBetaHRadial, p, hC, betaRadialMoment, ofReal_mul, norm_mul,
      norm_real, Real.norm_of_nonneg hn.le] using mul_le_mul_of_nonneg_left h hn.le
  constructor
  · have h := hBound (w := fun _ => 1) continuous_const (by simp)
    simp only [ofReal_one, one_mul, hI] at h
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hB (by
      simpa [div_eq_mul_inv] using (div_le_one (by positivity : 0 < p + 1)).mpr hnp)
  · have h := hBound (w := fun s => 1 - s) (continuous_const.sub continuous_id)
      (fun s hs => sub_nonneg.mpr hs.2)
    simp only [ofReal_sub, ofReal_one, hW] at h
    refine h.trans ?_
    have heq : n * ((1 / (p + 1) - 1 / (p + 2)) * B) =
        (n / (p + 1)) * (B / (p + 2)) := by
      field_simp
      ring
    rw [heq]
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr hnp)).trans
      (div_le_div_of_nonneg_left hB hn (by linarith))

private theorem norm_betaGRadial_le {t : ℝ} {k : ℕ} {r : ℂ} {B : ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ‖normalizedBetaG t k ((s : ℂ) * r)‖ ≤ B) :
    ‖normalizedBetaGRadial t k r (fun _ => 1)‖ ≤ ‖r‖ * B ∧
    ‖normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))‖ ≤ ‖r‖ * (B / 2) := by
  have h₁ := norm_radial_moment_le (w := fun _ => 1) (B := fun _ => B)
    continuous_const continuous_const (by simp) hg
  have h₂ := norm_radial_moment_le (w := fun s => 1 - s) (B := fun _ => B)
    (continuous_const.sub continuous_id) continuous_const (fun s hs => sub_nonneg.mpr hs.2) hg
  rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h₂
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, one_smul] at h₁
  simp only [ofReal_sub, ofReal_one] at h₂
  simp only [normalizedBetaGRadial, norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left (by simpa [betaRadialMoment] using h₁) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (h₂.trans_eq (by ring)) (norm_nonneg _)⟩

private theorem norm_betaOscillatory_coefficients {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} {z : ℂ} {B G R : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hR : ‖complexBetaAngle (-z)‖ ≤ R)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖normalizedBetaH t k ((s : ℂ) * complexBetaAngle z)‖ ≤ B)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (-z))‖ ≤ G) :
    ‖(complexBetaOscillatoryH t k z).1‖ ≤ B ∧
    ‖(complexBetaOscillatoryH t k z).2‖ ≤ B / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k z‖ ≤
      B * (1 + R * (G / 2)) + B / ((k : ℝ) + 2) * (1 + R * G) := by
  have hH := norm_betaHRadial_le ht k hB hh
  have hG' := norm_betaGRadial_le hg
  have hScale (w : ℂ) {A : ℝ} (h : ‖w‖ ≤ A) : ‖1 + (t : ℂ) * w‖ ≤ 1 + A := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact add_le_add_right ((mul_le_of_le_one_left (norm_nonneg _) ht₁.le).trans h) 1
  have hb := hScale _ (hG'.2.trans (mul_le_mul_of_nonneg_right hR (by positivity)))
  have hy := hScale _ (hG'.1.trans (mul_le_mul_of_nonneg_right hR hG))
  refine ⟨hH.1, hH.2, (norm_sub_le _ _).trans ?_⟩
  simp only [norm_mul]
  exact add_le_add (mul_le_mul hH.1 hb (norm_nonneg _) hB)
    (mul_le_mul hH.2 hy (norm_nonneg _) (by positivity))

/-- The bounds on the two right moments and the cross coefficient on the closed unit disk. -/
theorem norm_complexBetaOscillatoryCoefficients_disk {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(complexBetaOscillatoryH t k z).1‖ ≤ 1 ∧
    ‖(complexBetaOscillatoryH t k z).2‖ ≤ 1 / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k z‖ < 242 / 100 := by
  have hz' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hr := re_complexBetaAngle_pos (hz.trans_lt hπ)
  have hq := re_complexBetaAngle_pos (hz'.trans_lt hπ)
  have hk₀ : 0 < k := by omega
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (1 - t) / (k : ℝ) ≤ 1 / 100 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := norm_betaOscillatory_coefficients ht ht₁ (k := k) (z := z) (B := 1)
    (G := 101 / 100) (R := 11 / 4) zero_le_one (by norm_num)
    (complexBetaAngle_disk_geometry hz').1
    (fun s hs => norm_normalizedBetaH_le_one ht ht₁ k (radial_re_nonneg hr.le hs.1))
    (fun s hs => (norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀
      (radial_re_nonneg hq.le hs.1)).trans (by linarith))
  refine ⟨h.1, h.2.1, h.2.2.trans_lt ?_⟩
  have hInv : 1 / ((k : ℝ) + 2) ≤ 1 / 155 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith


private theorem differentiableAt_normalizedBetaH {t : ℝ} (ht : 0 < t) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (normalizedBetaH t k) z := by
  unfold normalizedBetaH
  have hden : 1 + z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))
  have hInv : DifferentiableAt ℂ (fun v : ℂ => (1 + v)⁻¹) z :=
    (differentiableAt_id.const_add 1).inv hden
  have h := hasDerivAt_complexBetaRight t (by linarith) k (mem_slitPlane_iff.mpr (.inl hz))
  exact (hInv.const_mul _).mul (h.differentiableAt.div_const _)

private theorem differentiableAt_betaHRadial_angle {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) {w : ℝ → ℂ} (hw : Continuous w) {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    DifferentiableAt ℂ (fun v => normalizedBetaHRadial t k (complexBetaAngle v) w) z := by
  let p : ℝ := (k : ℝ) + 1 + t
  have hw' : Continuous (fun s : ℝ => w s * (s ^ p : ℝ)) :=
    hw.mul (continuous_ofReal.comp (Real.continuous_rpow_const (by unfold p; positivity)))
  have h := (radial_moment_hasDerivAt (fun _ hp => differentiableAt_normalizedBetaH ht k hp)
    (fun _ hp => norm_normalizedBetaH_le_one ht ht₁ k hp.le) hw' (re_complexBetaAngle_pos hz)).2
  exact (h.differentiableAt.comp z (by unfold complexBetaAngle; fun_prop)).const_mul _

private theorem differentiableAt_betaGRadial_angle {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {w : ℝ → ℂ} (hw : Continuous w) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 2) :
    DifferentiableAt ℂ (fun v => normalizedBetaGRadial t k (complexBetaAngle v) w) z := by
  have hA : DifferentiableAt ℂ complexBetaAngle z := by unfold complexBetaAngle; fun_prop
  have h := (radial_moment_hasDerivAt (fun _ hp => differentiableAt_normalizedBetaG ht₁ k hp)
    (fun _ hp => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk hp.le) hw
    (re_complexBetaAngle_pos hz)).2
  exact hA.mul (h.differentiableAt.comp z hA)

private theorem differentiableOn_betaOscillatoryK {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (complexBetaOscillatoryK t k) (Metric.ball 0 (Real.pi / 2)) := by
  intro z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
  have hzNeg : ‖-z‖ < Real.pi / 2 := by rwa [norm_neg]
  have hneg : DifferentiableAt ℂ (fun v : ℂ => -v) z := differentiableAt_id.neg
  have hw₁ : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hw₂ : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have hH₁ := differentiableAt_betaHRadial_angle ht ht₁ k hw₁ hz'
  have hH₂ := differentiableAt_betaHRadial_angle ht ht₁ k hw₂ hz'
  have hb := ((differentiableAt_betaGRadial_angle ht ht₁ hk hw₂ hzNeg).comp z hneg)
  have hy := ((differentiableAt_betaGRadial_angle ht ht₁ hk hw₁ hzNeg).comp z hneg)
  exact ((hH₁.mul ((hb.const_mul (t : ℂ)).const_add 1)).sub
    (hH₂.mul ((hy.const_mul (t : ℂ)).const_add 1))).differentiableWithinAt

private theorem differentiableOn_betaQuadraticNumerator {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) (k : ℕ) :
    DifferentiableOn ℂ (betaQuadraticNumerator t k) (Metric.ball 0 (Real.pi / 2)) := by
  intro z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
  have hzNeg : ‖-z‖ < Real.pi / 2 := by rwa [norm_neg]
  have hneg : DifferentiableAt ℂ (fun v : ℂ => -v) z := differentiableAt_id.neg
  have hw₁ : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hw₂ : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have h₁ := differentiableAt_betaHRadial_angle ht ht₁ k hw₁ hz'
  have h₂ := differentiableAt_betaHRadial_angle ht ht₁ k hw₂ hz'
  have h₁neg := (differentiableAt_betaHRadial_angle ht ht₁ k hw₁ hzNeg).comp z hneg
  have h₂neg := (differentiableAt_betaHRadial_angle ht ht₁ k hw₂ hzNeg).comp z hneg
  exact (((h₁.mul h₂neg).sub (h₁neg.mul h₂)).div_const (2 * I)).differentiableWithinAt

private theorem betaOscillatoryJ_eq_quotient (t : ℝ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    complexBetaOscillatoryJ t k z = betaQuadraticNumerator t k z / Complex.sin z := by
  unfold complexBetaOscillatoryJ
  rw [dslope_div_sin_eq_quotient _ hz]
  simp [betaQuadraticNumerator, neg_zero]

private theorem norm_le_on_closedUnitDisk {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (Real.pi / 2)))
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ C := by
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hd := hf.mono (Metric.closedBall_subset_ball (x := (0 : ℂ)) hπ)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) (C := C) (fun w hw => hC w ?_) ?_
  · simpa [Metric.mem_sphere] using Metric.frontier_ball_subset_sphere hw
  · rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_closedBall, dist_zero_right]
    exact hz

private theorem norm_betaQuadraticNumerator_le {t : ℝ} {k : ℕ} {z : ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (h₁ : ‖(complexBetaOscillatoryH t k z).1‖ ≤ B)
    (h₂ : ‖(complexBetaOscillatoryH t k z).2‖ ≤ B / ((k : ℝ) + 2))
    (h₁' : ‖(complexBetaOscillatoryH t k (-z)).1‖ ≤ B)
    (h₂' : ‖(complexBetaOscillatoryH t k (-z)).2‖ ≤ B / ((k : ℝ) + 2)) :
    ‖betaQuadraticNumerator t k z‖ ≤ B ^ 2 / ((k : ℝ) + 2) := by
  unfold betaQuadraticNumerator
  rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (B * (B / ((k : ℝ) + 2)) + B * (B / ((k : ℝ) + 2))) / 2 := by gcongr
    _ = _ := by ring

/-- The removable cross and quadratic quotients obey the reviewed unit disk bounds. -/
theorem norm_complexBetaOscillatoryQuotients_disk {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexBetaOscillatoryL t k z‖ < 6 ∧
    ‖complexBetaOscillatoryJ t k z‖ ≤ (5 / 4) / ((k : ℝ) + 2) := by
  have hk₀ : 0 < k := by omega
  have hL := differentiableOn_dslope_div_sin (differentiableOn_betaOscillatoryK ht ht₁ hk₀)
  have hJ := differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hK₀ := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := 0) (by simp)).2.2
  have hne (w : ℂ) (hw : ‖w‖ = 1) : w ≠ 0 := by
    rintro rfl
    simp at hw
  constructor
  · refine (norm_le_on_closedUnitDisk hL (C := 242 / 41) (fun w hw => ?_) hz).trans_lt (by norm_num)
    change ‖complexBetaOscillatoryL t k w‖ ≤ _
    rw [complexBetaOscillatoryL, dslope_div_sin_eq_quotient _ (hne w hw), norm_div]
    have hs := norm_sin_ge_on_unit_sphere hw
    apply (div_le_iff₀ (by linarith)).mpr
    have hK := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk hw.le).2.2
    exact (norm_sub_le _ _).trans (by linarith)
  · apply norm_le_on_closedUnitDisk hJ (fun w hw => ?_) hz
    change ‖complexBetaOscillatoryJ t k w‖ ≤ _
    rw [betaOscillatoryJ_eq_quotient t k (hne w hw), norm_div]
    have hs := norm_sin_ge_on_unit_sphere hw
    have hH := norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk hw.le
    have hH' := norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := -w)
      (by rw [norm_neg, hw])
    apply (div_le_iff₀ (by linarith)).mpr
    have hN := norm_betaQuadraticNumerator_le zero_le_one hH.1 hH.2.1 hH'.1 hH'.2.1
    refine hN.trans ?_
    have hn : 0 < (k : ℝ) + 2 := by positivity
    field_simp
    linarith


private theorem normalizedBetaG_conj_of_im_ne_zero (t : ℝ) (k : ℕ) {r : ℂ}
    (hr : r.im ≠ 0) : conj (normalizedBetaG t k r) = normalizedBetaG t k (conj r) := by
  simp only [normalizedBetaG, map_mul, map_inv₀, map_add, map_one, conj_ofReal, map_div₀]
  congr 2
  unfold complexBetaLeft
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y _
  have hs : (y : ℂ) + r ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hr))
  have hp := conj_cpow ((y : ℂ) + r) (t : ℂ) (slitPlane_arg_ne_pi hs)
  simp only [conj_ofReal] at hp
  rw [map_mul, conj_ofReal, ← hp, map_add, conj_ofReal]

private theorem normalizedBetaH_conj (t : ℝ) (k : ℕ) {r : ℂ}
    (hr : 0 ≤ r.re ∨ r.im ≠ 0) : conj (normalizedBetaH t k r) = normalizedBetaH t k (conj r) := by
  simp only [normalizedBetaH, map_mul, map_inv₀, map_add, map_one, conj_ofReal, map_div₀]
  congr 2
  unfold complexBetaRight
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  have hs : 1 + r * (y : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, zero_add,
      mul_zero, sub_zero]
    exact hr.imp (fun h => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h hy.1.le))
      (fun h => mul_ne_zero h hy.1.ne')
  have hp := conj_cpow (1 + r * (y : ℂ)) ((-t : ℝ) : ℂ) (slitPlane_arg_ne_pi hs)
  simp only [conj_ofReal] at hp
  rw [map_mul, conj_ofReal, ← hp, map_add, map_mul, map_one, conj_ofReal]

private theorem betaRadialMoment_conj_of_im_ne_zero {f : ℂ → ℂ} {w : ℝ → ℝ}
    (hf : ∀ v : ℂ, v.im ≠ 0 → conj (f v) = f (conj v)) {r : ℂ} (hr : r.im ≠ 0) :
    conj (betaRadialMoment f r (fun s => (w s : ℂ))) =
        betaRadialMoment f (conj r) (fun s => (w s : ℂ)) := by
  unfold betaRadialMoment
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [map_mul, conj_ofReal, hf _ (by simpa [mul_im] using mul_ne_zero hs.1.ne' hr),
    map_mul, conj_ofReal]

private theorem betaGRadial_conj_of_im_ne_zero (t : ℝ) (k : ℕ) {r : ℂ} (hr : r.im ≠ 0)
    (w : ℝ → ℝ) :
    conj (normalizedBetaGRadial t k r (fun s => (w s : ℂ))) =
      normalizedBetaGRadial t k (conj r) (fun s => (w s : ℂ)) := by
  change conj (r * betaRadialMoment (normalizedBetaG t k) r (fun s => (w s : ℂ))) = _
  rw [map_mul, betaRadialMoment_conj_of_im_ne_zero
    (fun _ => normalizedBetaG_conj_of_im_ne_zero t k) hr]
  rfl

private theorem betaHRadial_conj_of_im_ne_zero (t : ℝ) (k : ℕ) {r : ℂ} (hr : r.im ≠ 0)
    (w : ℝ → ℝ) :
    conj (normalizedBetaHRadial t k r (fun s => (w s : ℂ))) =
      normalizedBetaHRadial t k (conj r) (fun s => (w s : ℂ)) := by
  have h (v : ℂ) : normalizedBetaHRadial t k v (fun s => (w s : ℂ)) =
      ((k : ℂ) + 2) * betaRadialMoment (normalizedBetaH t k) v
        (fun s => ((w s * s ^ ((k : ℝ) + 1 + t) : ℝ) : ℂ)) := by
    simp only [normalizedBetaHRadial, betaRadialMoment, ofReal_mul]
  rw [h, map_mul, h, betaRadialMoment_conj_of_im_ne_zero
    (fun v hv => normalizedBetaH_conj t k (r := v) (.inr hv)) hr]
  simp only [map_add, map_natCast, map_ofNat]

private theorem complexBetaAngle_real_im (u : ℝ) : (complexBetaAngle (u : ℂ)).im = -Real.sin u := by
  rw [complexBetaAngle, ← ofReal_neg, exp_ofReal_mul_I]
  simp only [Real.cos_neg, ofReal_cos, Real.sin_neg, ofReal_neg, ofReal_sin, neg_mul,
    add_im, cos_ofReal_im, neg_im, mul_im, I_im, mul_one, sin_ofReal_im, I_re, mul_zero,
    add_zero, zero_add, neg_inj]
  rw [← ofReal_sin, ofReal_re]

/-- At interior real angles the cross coefficient and quadratic quotient
are the factors in `Q_div_eq_normalizedBetaCorrelation`. -/
theorem complexBetaOscillatory_real {t u : ℝ} {k : ℕ} (hu : 0 < u) (huπ : u < Real.pi) :
    let r := exp (-(u : ℂ) * I)
    let H₁ := normalizedBetaHRadial t k r (fun _ => 1)
    let H₂ := normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))
    let y := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun _ => 1)
    let b := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))
    complexBetaOscillatoryK t k (u : ℂ) = H₁ * conj b - H₂ * conj y ∧
    complexBetaOscillatoryJ t k (u : ℂ) = (((H₁ * conj H₂).im / Real.sin u : ℝ) : ℂ) := by
  dsimp only
  let r := complexBetaAngle (u : ℂ)
  have hr : r.im ≠ 0 := by
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne'
  have hG₁ := betaGRadial_conj_of_im_ne_zero t k hr (fun _ => 1)
  have hG₂ := betaGRadial_conj_of_im_ne_zero t k hr (fun s => 1 - s)
  have hH₁ := betaHRadial_conj_of_im_ne_zero t k hr (fun _ => 1)
  have hH₂ := betaHRadial_conj_of_im_ne_zero t k hr (fun s => 1 - s)
  simp only [ofReal_one, ofReal_sub] at hG₁ hG₂ hH₁ hH₂
  constructor
  · dsimp only [complexBetaOscillatoryK, complexBetaOscillatoryH]
    rw [← conj_complexBetaAngle, ← hG₁, ← hG₂]
    simp only [map_add, map_mul, map_one, conj_ofReal]
    rfl
  · rw [betaOscillatoryJ_eq_quotient t k (ofReal_ne_zero.mpr hu.ne'), betaQuadraticNumerator]
    dsimp only [complexBetaOscillatoryH]
    rw [← conj_complexBetaAngle, ← hH₁, ← hH₂, ofReal_div, ofReal_sin]
    congr 1
    let a := normalizedBetaHRadial t k r (fun _ => 1)
    let b := normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))
    change (a * conj b - conj a * b) / (2 * I) = ↑(a * conj b).im
    have he : a * conj b - conj a * b = (2 * I) * ↑(a * conj b).im := by
      apply Complex.ext
      · simp [mul_re, mul_im]
      · simp [mul_re, mul_im]
        ring
    rw [he]
    field_simp [I_ne_zero]

private theorem norm_complexBetaAngle_real (u : ℝ) : ‖complexBetaAngle (u : ℂ)‖ = 1 :=
  betaAngle_norm u

private theorem radial_denominator_of_real_angle {u : ℝ} (hc : |Real.cos u| ≤ 3 / 4)
    (a : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + complexBetaAngle (u : ℂ) * (a : ℂ)‖ := by
  let r := complexBetaAngle (u : ℂ)
  have hr : r.re = Real.cos u := betaAngle_re u
  have hcs : (Real.cos u) ^ 2 ≤ (3 / 4) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  have hq : ‖1 + r * (a : ℂ)‖ ^ 2 = 1 + 2 * a * r.re + a ^ 2 := by
    have hN : ‖r‖ ^ 2 = 1 := by rw [norm_complexBetaAngle_real]; norm_num
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im,
      ofReal_re, ofReal_im, mul_re, mul_im, mul_zero, sub_zero, zero_add] at hN ⊢
    linear_combination a ^ 2 * hN
  change (33 / 50 : ℝ) ^ 2 ≤ ‖1 + r * (a : ℂ)‖ ^ 2
  rw [hq, hr]
  nlinarith only [hcs, sq_nonneg (a + Real.cos u)]

private theorem norm_oscillatoryH_radial_real {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) (hc : |Real.cos u| ≤ 3 / 4) (s : ℝ) :
    ‖normalizedBetaH t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ 23 / 10 := by
  refine (norm_normalizedBetaH_le_of_denominator ht ht₁ k (B := 33 / 50)
    (by norm_num) (by norm_num) (fun y _ => ?_)).trans (by norm_num)
  have he : (s : ℂ) * complexBetaAngle (u : ℂ) * (y : ℂ) =
      complexBetaAngle (u : ℂ) * ((s * y : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  exact radial_denominator_of_real_angle hc _

private theorem norm_oscillatoryG_radial_real {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hsin : Real.sin u ≠ 0) (hc : |Real.cos u| ≤ 3 / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ 154 / 100 := by
  have hk₀ : 0 < k := by omega
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (1 - t) / (k : ℝ) ≤ 1 / 153 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rcases hs.1.eq_or_lt with h | h
  · have hs₀ : s = 0 := h.symm
    rw [hs₀, ofReal_zero, zero_mul]
    exact (norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀ (z := 0) (by simp)).trans (by linarith)
  · have hslit : (s : ℂ) * complexBetaAngle (u : ℂ) ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (.inr ?_)
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, complexBetaAngle_real_im]
      exact mul_ne_zero h.ne' (neg_ne_zero.mpr hsin)
    have hden := radial_denominator_of_real_angle hc s
    rw [mul_comm] at hden
    have hG := norm_normalizedBetaG_le_of_denominator ht ht₁ hk₀ hslit
      (B := 33 / 50) (by norm_num) (by norm_num) hden
    rw [norm_mul, norm_complexBetaAngle_real, norm_real, Real.norm_of_nonneg hs.1, mul_one] at hG
    refine hG.trans ?_
    calc
      _ ≤ (1 : ℝ) / (33 / 50) + (1 / 153) * (1 / (33 / 50) ^ 2) := by
        gcongr
        exact hs.2
      _ ≤ _ := by norm_num

/-- The two right moments, cross coefficient and quadratic quotient
on the middle real arc, `-3/4 ≤ -cos u ≤ 3/4`. -/
theorem norm_complexBetaOscillatory_real_arc {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    ‖(complexBetaOscillatoryH t k (u : ℂ)).1‖ ≤ 23 / 10 ∧
    ‖(complexBetaOscillatoryH t k (u : ℂ)).2‖ ≤ (23 / 10) / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k (u : ℂ)‖ < 42 / 10 ∧
    ‖complexBetaOscillatoryJ t k (u : ℂ)‖ < (82 / 10) / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryL t k (u : ℂ)‖ < 13 := by
  let n : ℝ := (k : ℝ) + 2
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < n := by unfold n; positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hsin : 13 / 20 < Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 13 / 20 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  have hG (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) :
      ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (-(u : ℂ)))‖ ≤ 154 / 100 := by
    rw [← ofReal_neg]
    exact norm_oscillatoryG_radial_real ht ht₁ hk (by simpa [Real.sin_neg] using hs.ne')
      (by simpa [Real.cos_neg] using hc) h
  have h := norm_betaOscillatory_coefficients ht ht₁ (k := k) (z := (u : ℂ)) (B := 23 / 10)
    (G := 154 / 100) (R := 1) (by norm_num) (by norm_num)
    (by rw [← ofReal_neg, norm_complexBetaAngle_real])
    (fun s _ => norm_oscillatoryH_radial_real ht ht₁ k hc s) hG
  have hHNeg : ‖(complexBetaOscillatoryH t k (-(u : ℂ))).1‖ ≤ 23 / 10 ∧
      ‖(complexBetaOscillatoryH t k (-(u : ℂ))).2‖ ≤ (23 / 10) / n := by
    exact norm_betaHRadial_le ht k (by norm_num) (fun s _ => by
      rw [← ofReal_neg]
      exact norm_oscillatoryH_radial_real ht ht₁ k (by simpa [Real.cos_neg] using hc) s)
  have hK : ‖complexBetaOscillatoryK t k (u : ℂ)‖ < 42 / 10 := by
    refine h.2.2.trans_lt ?_
    have hInv : (23 / 10) / n ≤ (23 / 10) / 155 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by unfold n; linarith)
    change (23 / 10) * (1 + 1 * ((154 / 100) / 2)) + (23 / 10) / n * (1 + 1 * (154 / 100)) < _
    linarith
  refine ⟨h.1, h.2.1, hK, ?_, ?_⟩
  · have hN := norm_betaQuadraticNumerator_le (by norm_num) h.1 h.2.1 hHNeg.1 hHNeg.2
    rw [betaOscillatoryJ_eq_quotient t k (ofReal_ne_zero.mpr hu.ne'), norm_div,
      ← ofReal_sin, norm_real, Real.norm_of_nonneg hs.le]
    apply (div_lt_iff₀ hs).mpr
    refine hN.trans_lt ?_
    change ((23 / 10) ^ 2) / n < ((82 / 10) / n) * Real.sin u
    field_simp
    linarith
  · have hK₀ := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := 0) (by simp)).2.2
    rw [complexBetaOscillatoryL, dslope_div_sin_eq_quotient _ (ofReal_ne_zero.mpr hu.ne'),
      norm_div, ← ofReal_sin, norm_real, Real.norm_of_nonneg hs.le]
    apply (div_lt_iff₀ hs).mpr
    exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Cauchy's bounds on the radius-`1/2` circles centered at the first short arc. -/
theorem norm_complexBetaOscillatory_derivatives {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hu : 0 ≤ u) (hu' : u ≤ 2 / ((k : ℝ) + 2 + t)) :
    ‖deriv (complexBetaOscillatoryL t k) (u : ℂ)‖ ≤ 12 ∧
    ‖iteratedDeriv 2 (complexBetaOscillatoryL t k) (u : ℂ)‖ ≤ 48 ∧
    ‖iteratedDeriv 2 (complexBetaOscillatoryJ t k) (u : ℂ)‖ ≤ 10 / ((k : ℝ) + 2) := by
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : u < 1 / 2 := hu'.trans_lt (by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith)
  have hball : Metric.closedBall (u : ℂ) (1 / 2) ⊆ Metric.ball 0 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have h := norm_add_le (w - (u : ℂ)) (u : ℂ)
    rw [sub_add_cancel, norm_real, Real.norm_of_nonneg hu] at h
    linarith
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsub := hball.trans (Metric.ball_subset_ball hπ.le)
  have hL := differentiableOn_dslope_div_sin
    (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
  have hJ := differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hC (w : ℂ) (hw : w ∈ Metric.sphere (u : ℂ) (1 / 2)) :=
    norm_complexBetaOscillatoryQuotients_disk ht ht₁ hk (z := w)
      (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using
        (hball (Metric.sphere_subset_closedBall hw))))
  have h₁ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : 0 < (1 / 2 : ℝ)) ((hL.mono hsub).diffContOnCl_ball subset_rfl)
    (fun w hw => (hC w hw).1.le)
  have h₂ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : 0 < (1 / 2 : ℝ)) ((hL.mono hsub).diffContOnCl_ball subset_rfl)
    (fun w hw => (hC w hw).1.le)
  have h₃ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : 0 < (1 / 2 : ℝ)) ((hJ.mono hsub).diffContOnCl_ball subset_rfl)
    (fun w hw => (hC w hw).2)
  norm_num at h₁ h₂
  exact ⟨h₁, h₂, h₃.trans_eq (by ring)⟩

private theorem normalizedBetaH_ofReal_lower {t s : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, normalizedBetaH t k (s : ℂ) = (c : ℂ) ∧ betaD t k / 4 ≤ c := by
  let w (y : ℝ) := y ^ k * (1 - y) ^ t
  let f (y : ℝ) := w y * (1 + s * y) ^ (-t)
  let M := realBetaIntegral ((k : ℝ) + 1) (1 + t)
  have hM : 0 < M := by
    unfold M
    rw [realBetaIntegral_eq_gamma (by positivity) (by positivity)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))
  have hmass : (∫ y : ℝ in 0..1, w y) = M := by
    simp [w, M, realBetaIntegral, Real.rpow_natCast, add_comm 1 t]
  have hf : complexBetaRight t k (s : ℂ) = ((∫ y in 0..1, f y : ℝ) : ℂ) := by
    rw [complexBetaRight, ← intervalIntegral.integral_ofReal]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    dsimp only
    have hs₀ := hs.1
    have hy₀ := hy.1.le
    rw [show 1 + (s : ℂ) * (y : ℂ) = ((1 + s * y : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 + s * y)]
    simp only [f, w, ofReal_mul]
  have hI : M / 2 ≤ ∫ y in 0..1, f y := by
    have hw : Continuous w :=
      (continuous_id.pow k).mul ((Real.continuous_rpow_const ht.le).comp
        (continuous_const.sub continuous_id))
    have hb : ContinuousOn (fun y : ℝ => 1 + s * y) (Icc 0 1) := by fun_prop
    have hfi : ContinuousOn f (Icc 0 1) :=
      hw.continuousOn.mul (hb.rpow_const (fun y hy => .inl
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 hy.1)))))
    rw [← hmass, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hw.mul_const _).intervalIntegrable 0 1)
      (hfi.intervalIntegrable_of_Icc zero_le_one)
    intro y hy
    have h₁ : 1 ≤ 1 + s * y := by have := mul_nonneg hs.1 hy.1; linarith
    have h₂ : 1 + s * y ≤ 2 := by nlinarith [mul_le_mul hs.2 hy.2 hy.1 zero_le_one]
    have hp : (2 : ℝ)⁻¹ ≤ (1 + s * y) ^ (-t) := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -1 ≤ -t)).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) h₂ (by linarith))
    exact mul_le_mul_of_nonneg_left hp
      (mul_nonneg (pow_nonneg hy.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _))
  use betaD t k * (1 + s)⁻¹ * ((∫ y in 0..1, f y) / M)
  constructor
  · rw [normalizedBetaH, hf]
    push_cast
    rfl
  · have hd : 0 ≤ betaD t k := by unfold betaD; positivity
    have hs' : (2 : ℝ)⁻¹ ≤ (1 + s)⁻¹ := inv_anti₀ (by linarith [hs.1]) (by linarith [hs.2])
    have hI' : 1 / 2 ≤ (∫ y in 0..1, f y) / M := (le_div_iff₀ hM).mpr (by linarith)
    calc
      _ = betaD t k * (2 : ℝ)⁻¹ * (1 / 2) := by ring
      _ ≤ _ := by gcongr

private theorem normalizedBetaG_ofReal_nonneg {t s : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) (hs : 0 ≤ s) : 0 ≤ (normalizedBetaG t k (s : ℂ)).re := by
  let F (y : ℝ) := y ^ k * (1 - y) ^ (-t) * (y + s) ^ t
  have h : complexBetaLeft t k (s : ℂ) = ((∫ y in (0 : ℝ)..1, F y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, complexBetaLeft]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hyS : 0 ≤ y + s := add_nonneg hy.1.le hs
    simp only [F, ofReal_mul, ofReal_cpow hyS, ofReal_add]
  have hM : 0 < realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) := by
    rw [realBetaIntegral_eq_gamma (by positivity) (by linarith)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by positivity))
  have hI : 0 ≤ ∫ y in (0 : ℝ)..1, F y := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro y hy
    exact mul_nonneg (mul_nonneg (pow_nonneg hy.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _))
      (Real.rpow_nonneg (add_nonneg hy.1 hs) _)
  rw [normalizedBetaG, h, show 1 + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_inv, ← ofReal_div, ← ofReal_mul, ← ofReal_mul, ofReal_re]
  unfold betaD
  positivity

/-- The endpoint cross coefficient is real and strictly larger than `1/5`. -/
theorem complexBetaOscillatoryK_zero {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) :
    (complexBetaOscillatoryK t k 0).im = 0 ∧ 1 / 5 < (complexBetaOscillatoryK t k 0).re := by
  let n : ℝ := (k : ℝ) + 2
  let p : ℝ := (k : ℝ) + 1 + t
  let d := betaD t k
  let h := normalizedBetaH t k
  let g := normalizedBetaG t k
  have hd : 0 ≤ d := by unfold d betaD; positivity
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 155 ≤ n := by unfold n; linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hH {w : ℝ → ℝ} :
      normalizedBetaHRadial t k 1 (fun s => (w s : ℂ)) =
        ((n * ∫ s in (0 : ℝ)..1, (w s * s ^ p) * (h (s : ℂ)).re : ℝ) : ℂ) := by
    rw [ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hnC : (n : ℂ) = (k : ℂ) + 2 := by simp [n]
    rw [hnC, normalizedBetaHRadial]
    congr 1
    apply integral_congr_Ioo_of_le zero_le_one
    intro s hs
    obtain ⟨c, hc, _⟩ := normalizedBetaH_ofReal_lower ht ht₁ k ⟨hs.1.le, hs.2.le⟩
    simp [p, h, hc]
  have hG {w : ℝ → ℝ} :
      1 + (t : ℂ) * normalizedBetaGRadial t k 1 (fun s => (w s : ℂ)) =
        ((1 + t * ∫ s in (0 : ℝ)..1, w s * (g (s : ℂ)).re : ℝ) : ℂ) := by
    simp only [normalizedBetaGRadial, one_mul, ofReal_add, ofReal_one, ofReal_mul]
    congr 2
    rw [← intervalIntegral.integral_ofReal]
    apply integral_congr_Ioo_of_le zero_le_one
    intro s hs
    obtain ⟨a, ha⟩ := normalizedBetaG_real t k hs.1.le
    simp [g, ha]
  let H₁ := n * ∫ s in (0 : ℝ)..1, ((1 : ℝ) * s ^ p) * (h (s : ℂ)).re
  let H₂ := n * ∫ s in (0 : ℝ)..1, ((1 - s) * s ^ p) * (h (s : ℂ)).re
  let y := 1 + t * ∫ s in (0 : ℝ)..1, (1 : ℝ) * (g (s : ℂ)).re
  let b := 1 + t * ∫ s in (0 : ℝ)..1, (1 - s) * (g (s : ℂ)).re
  have hH₁ : normalizedBetaHRadial t k 1 (fun _ => 1) = (H₁ : ℂ) := by
    simpa only [H₁, ofReal_one] using (hH (w := fun _ => 1))
  have hH₂ : normalizedBetaHRadial t k 1 (fun s => 1 - (s : ℂ)) = (H₂ : ℂ) := by
    simpa only [H₂, ofReal_sub, ofReal_one] using (hH (w := fun s => 1 - s))
  have hy : 1 + (t : ℂ) * normalizedBetaGRadial t k 1 (fun _ => 1) = (y : ℂ) := by
    simpa only [y, ofReal_one] using (hG (w := fun _ => 1))
  have hb : 1 + (t : ℂ) * normalizedBetaGRadial t k 1 (fun s => 1 - (s : ℂ)) = (b : ℂ) := by
    simpa only [b, ofReal_sub, ofReal_one] using (hG (w := fun s => 1 - s))
  have hb₁ : 1 ≤ b := by
    have hI : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (g (s : ℂ)).re :=
      intervalIntegral.integral_nonneg zero_le_one (fun s hs =>
        mul_nonneg (sub_nonneg.mpr hs.2) (normalizedBetaG_ofReal_nonneg ht ht₁ k hs.1))
    exact le_add_of_nonneg_right (mul_nonneg ht.le hI)
  have hy₃ : |y| ≤ 3 := by
    have hy' := (norm_betaGRadial_le (t := t) (k := k) (r := 1) (B := 101 / 100)
      (fun s hs => by
        simp only [mul_one]
        have hk₀ : 0 < k := by omega
        have h := norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀
          (z := (s : ℂ)) (by simpa using hs.1)
        exact h.trans (by
          have hε : (1 - t) / (k : ℝ) ≤ 1 / 100 :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          linarith))).1
    rw [norm_one, one_mul] at hy'
    have hY := norm_add_le (1 : ℂ) ((t : ℂ) * normalizedBetaGRadial t k 1 (fun _ => 1))
    rw [hy, norm_real, Real.norm_eq_abs, norm_one, norm_mul, norm_real,
      Real.norm_of_nonneg ht.le] at hY
    have hprod := mul_le_of_le_one_left
      (norm_nonneg (normalizedBetaGRadial t k 1 (fun _ => 1))) ht₁.le
    linarith
  have hH₂' : |H₂| ≤ 1 / n := by
    have hs := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := 0) (by simp)).2.1
    simpa only [complexBetaOscillatoryH, complexBetaAngle, neg_zero, zero_mul, exp_zero,
      hH₂, norm_real, Real.norm_eq_abs] using hs
  have hH₁' : (d / 4) * (n / (p + 1)) ≤ H₁ := by
    have hI : (∫ s in (0 : ℝ)..1, (d / 4) * s ^ p) ≤
        ∫ s in (0 : ℝ)..1, 1 * s ^ p * (h (s : ℂ)).re := by
      have hw : Continuous (fun s : ℝ => s ^ p) := Real.continuous_rpow_const hp
      have hcont : ContinuousOn (fun s : ℝ => (h (s : ℂ)).re) (Ioo 0 1) := by
        intro s hs
        have hc := (differentiableAt_normalizedBetaH ht k (z := (s : ℂ))
          (by simpa using hs.1)).continuousAt
        have hre := continuous_re.continuousAt.comp (hc.comp continuous_ofReal.continuousAt)
        exact hre.continuousWithinAt
      have hInt : IntervalIntegrable (fun s : ℝ => 1 * s ^ p * (h (s : ℂ)).re) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have hwInt := hw.intervalIntegrable (μ := volume) 0 1
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hwInt
        apply hwInt.mono' (((continuousOn_const.mul hw.continuousOn).mul hcont).aestronglyMeasurable
          measurableSet_Ioo)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
        have hS := norm_normalizedBetaH_le_one ht ht₁ k (r := (s : ℂ)) (by simpa using hs.1.le)
        have hre := (abs_re_le_norm (h (s : ℂ))).trans hS
        change ‖1 * s ^ p * (h (s : ℂ)).re‖ ≤ s ^ p
        rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) hre
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((hw.const_mul _).intervalIntegrable 0 1) hInt
      intro s hs
      obtain ⟨c, hc, hdc⟩ := normalizedBetaH_ofReal_lower ht ht₁ k ⟨hs.1.le, hs.2.le⟩
      simpa only [h, hc, ofReal_re, one_mul, mul_comm (d / 4)] using
        mul_le_mul_of_nonneg_left hdc (Real.rpow_nonneg hs.1.le p)
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p)),
      Real.zero_rpow (by positivity : p + 1 ≠ 0), Real.one_rpow, sub_zero] at hI
    have hmul := mul_le_mul_of_nonneg_left hI (by linarith : 0 ≤ n)
    linarith only [hmul, show n * (d / 4 * (1 / (p + 1))) = d / 4 * (n / (p + 1)) by ring]
  have hK : complexBetaOscillatoryK t k 0 = ((H₁ * b - H₂ * y : ℝ) : ℂ) := by
    dsimp only [complexBetaOscillatoryK, complexBetaOscillatoryH]
    simp only [complexBetaAngle, neg_zero, zero_mul, exp_zero, hH₁, hH₂, hy, hb,
      ofReal_sub, ofReal_mul]
  rw [hK, ofReal_im, ofReal_re]
  refine ⟨rfl, ?_⟩
  have hH₁₀ : 0 ≤ H₁ := (by positivity : 0 ≤ (d / 4) * (n / (p + 1))).trans hH₁'
  have hA := le_mul_of_one_le_right hH₁₀ hb₁
  have hB : H₂ * y ≤ (1 / n) * 3 := by
    calc
      _ ≤ |H₂ * y| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have hd' : 99 / 100 ≤ d := by
    refine le_trans ?_ (beta_normalizer_bounds t ht ht₁ k).1.le
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hm : (99 / 100 : ℝ) ≤ n / (p + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [p, n]
    linarith
  have hC : (99 / 100 : ℝ) / 4 * (99 / 100) ≤ d / 4 * (n / (p + 1)) := by gcongr
  have hD : 1 / n ≤ 1 / 155 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn
  linarith

/-- The oscillatory part of the correlation in the normalization by (A^2 t ρ). -/
def normalizedBetaOscillatory (t : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  (complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryK t k (u : ℂ)).im /
      (n * Real.sin u) -
    (t * betaRho t k / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re

/-- The oscillatory contribution at the removable angular endpoint. -/
def normalizedBetaOscillatoryAtZero (t : ℝ) (k : ℕ) : ℝ :=
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  (-(complexBetaOscillatoryK t k 0).re) * (m / n) +
    (complexBetaOscillatoryL t k 0).im / n -
    (t * betaRho t k / n ^ 2) * (complexBetaOscillatoryJ t k 0).re

private theorem complexBetaAngle_phase {u a : ℝ} (hu : 0 < u) (huπ : u < Real.pi) :
    complexBetaAngle (u : ℂ) ^ (a : ℂ) = complexBetaAngle ((a * u : ℝ) : ℂ) := by
  unfold complexBetaAngle
  rw [cpow_def_of_ne_zero (exp_ne_zero _), Complex.log_exp (by simp [mul_im]; linarith)
    (by simp [mul_im]; linarith [Real.pi_pos]), ofReal_mul]
  congr 1
  ring

/-- The normalized cross and quadratic terms of the existing beta correlation. -/
theorem normalizedBetaOscillatory_eq {t u : ℝ} {k : ℕ} (hu : 0 < u) (huπ : u < Real.pi) :
    let r := exp (-(u : ℂ) * I)
    let n : ℝ := (k : ℝ) + 2
    let H₁ := normalizedBetaHRadial t k r (fun _ => 1)
    let H₂ := normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))
    let y := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun _ => 1)
    let b := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))
    normalizedBetaOscillatory t k u =
      (r ^ ((n + t : ℝ) : ℂ) * (H₁ * conj b - H₂ * conj y)).im / (n * Real.sin u) -
        (t * betaRho t k / n ^ 2) * (H₁ * conj H₂).im / Real.sin u := by
  dsimp only
  obtain ⟨hK, hJ⟩ := complexBetaOscillatory_real (t := t) (k := k) hu huπ
  dsimp only [normalizedBetaOscillatory]
  rw [← complexBetaAngle_phase hu huπ, hK, hJ, ofReal_re]
  simp only [complexBetaAngle, mul_div_assoc]

private theorem normalizedBetaOscillatory_eq_centered {t u : ℝ} {k : ℕ}
    (hK₀ : (complexBetaOscillatoryK t k 0).im = 0) (hu : u ≠ 0)
    (hs : Real.sin u ≠ 0) :
    let n : ℝ := (k : ℝ) + 2
    let m := n + t
    normalizedBetaOscillatory t k u =
      -(complexBetaOscillatoryK t k 0).re * ((Real.sin (m * u) / Real.sin u) / n) +
        (complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)).im / n -
        (t * betaRho t k / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re := by
  dsimp only
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let v := complexBetaAngle ((m * u : ℝ) : ℂ)
  let K := complexBetaOscillatoryK t k
  let L := complexBetaOscillatoryL t k
  have hL : L (u : ℂ) = (K (u : ℂ) - K 0) / (Real.sin u : ℂ) := by
    dsimp only [L, complexBetaOscillatoryL]
    rw [dslope_div_sin_eq_quotient _ (ofReal_ne_zero.mpr hu),
      ofReal_sin]
  have hEq : K (u : ℂ) = K 0 + (Real.sin u : ℂ) * L (u : ℂ) := by
    rw [hL, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hs)]
    ring
  have hIm : (v * K 0).im = -Real.sin (m * u) * (K 0).re := by
    dsimp only [v]
    rw [mul_im, hK₀, complexBetaAngle_real_im, mul_zero, zero_add]
  unfold normalizedBetaOscillatory
  change (v * K (u : ℂ)).im / (n * Real.sin u) - _ = _
  rw [hEq, mul_add, add_im, hIm, mul_left_comm v, im_ofReal_mul]
  congr 1
  change (-Real.sin (m * u) * (K 0).re + Real.sin u * (v * L (u : ℂ)).im) /
      (n * Real.sin u) =
    -(K 0).re * ((Real.sin (m * u) / Real.sin u) / n) + (v * L (u : ℂ)).im / n
  have hn : n ≠ 0 := by unfold n; positivity
  field_simp [hs, hn]

/-- The interior oscillatory term approaches its removable endpoint value. -/
theorem tendsto_normalizedBetaOscillatory_endpoint {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) :
    Tendsto (normalizedBetaOscillatory t k) (𝓝[≠] 0) (𝓝 (normalizedBetaOscillatoryAtZero t k)) := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  have hK := (complexBetaOscillatoryK_zero ht ht₁ hk).1
  have hL := differentiableOn_dslope_div_sin
    (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
  have hJ := differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hU : Metric.ball (0 : ℂ) (Real.pi / 2) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds _ Real.pi_div_two_pos
  have hcL : ContinuousAt (complexBetaOscillatoryL t k) 0 :=
    (hL.continuousOn 0 (mem_of_mem_nhds hU)).continuousAt hU
  have hcJ : ContinuousAt (complexBetaOscillatoryJ t k) 0 :=
    (hJ.continuousOn 0 (mem_of_mem_nhds hU)).continuousAt hU
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (m * u)) m 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (m * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul m)
  have htSin := hasDerivAt_div_sin_limit hsin (by simp)
  have hReal := continuous_ofReal.continuousAt (x := (0 : ℝ))
  have hE : ContinuousAt (fun u : ℝ =>
      (complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)).im) 0 := by
    have hA : Continuous (fun u : ℝ => complexBetaAngle ((m * u : ℝ) : ℂ)) := by
      unfold complexBetaAngle
      fun_prop
    exact continuous_im.continuousAt.comp
      (hA.continuousAt.mul (hcL.comp_of_eq hReal ofReal_zero))
  have hJ' : ContinuousAt (fun u : ℝ => (complexBetaOscillatoryJ t k (u : ℂ)).re) 0 :=
    continuous_re.continuousAt.comp (hcJ.comp_of_eq hReal ofReal_zero)
  have hLim := (((htSin.div_const n).const_mul (-(complexBetaOscillatoryK t k 0).re)).add
    (hE.continuousWithinAt.tendsto.div_const n)).sub
    (hJ'.continuousWithinAt.tendsto.const_mul (t * betaRho t k / n ^ 2))
  have hh : complexBetaAngle ((m * (0 : ℝ) : ℝ) : ℂ) = 1 := by simp [complexBetaAngle]
  rw [hh, one_mul, ofReal_zero] at hLim
  change Tendsto _ _ (𝓝 (normalizedBetaOscillatoryAtZero t k)) at hLim
  apply hLim.congr'
  have hπ : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [hπ, self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with u hπu hne
  have hs : Real.sin u ≠ 0 := fun h => hne ((Real.sin_eq_zero_iff_of_lt_of_lt hπu.1 hπu.2).mp h)
  exact (normalizedBetaOscillatory_eq_centered hK hne hs).symm

/-- The oscillatory term on the middle arc strictly exceeds its endpoint value. -/
theorem normalizedBetaOscillatoryAtZero_lt_of_middle_arc {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  let n : ℝ := (k : ℝ) + 2
  let a := t * betaRho t k
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 155 ≤ n := by dsimp [n]; linarith
  have hn₀ : 0 < n := by linarith
  have hf : 1 / 5 < (complexBetaOscillatoryK t k 0).re := (complexBetaOscillatoryK_zero ht ht₁ hk).2
  have hMain : 1 / 5 < (complexBetaOscillatoryK t k 0).re * ((n + t) / n) :=
    hf.trans_le (le_mul_of_one_le_right (by linarith) ((le_div_iff₀ hn₀).mpr (by linarith)))
  obtain ⟨hL₀, hJ₀⟩ := norm_complexBetaOscillatoryQuotients_disk ht ht₁ hk (z := 0) (by simp)
  obtain ⟨_, _, hK, hJ, _⟩ := norm_complexBetaOscillatory_real_arc ht ht₁ hk hu huπ hc
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hs' : 13 / 20 < Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 13 / 20 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  let P := complexBetaAngle ((((n + t) * u : ℝ)) : ℂ) * complexBetaOscillatoryK t k (u : ℂ)
  have hP : -((42 / 10) / (13 / 20)) / n < P.im / (n * Real.sin u) := by
    have hAP : |P.im| ≤ ‖complexBetaOscillatoryK t k (u : ℂ)‖ := by
      refine (abs_im_le_norm P).trans_eq ?_
      dsimp only [P]
      rw [norm_mul, norm_complexBetaAngle_real, one_mul]
    have h : -(42 / 10 : ℝ) < P.im := by linarith [(abs_le.mp hAP).1]
    calc
      _ ≤ -(42 / 10 : ℝ) / (n * Real.sin u) := by
        simp only [neg_div, neg_le_neg_iff]
        have he : (42 / 10 : ℝ) / (n * Real.sin u) = (42 / 10) / Real.sin u / n := by
          simp only [div_div, mul_assoc, mul_comm n (Real.sin u)]
        rw [he]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs'.le) hn₀.le
      _ < _ := div_lt_div_of_pos_right h (mul_pos hn₀ hs)
  have hB : (complexBetaOscillatoryL t k 0).im / n ≤ 6 / n :=
    div_le_div_of_nonneg_right ((im_le_norm _).trans hL₀.le) hn₀.le
  have hD : (complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re ≤ (10 : ℝ) / n := by
    have hh := (abs_re_le_norm _).trans hJ.le
    have hh₀ := (abs_re_le_norm _).trans hJ₀
    have hden := (div_le_div_iff_of_pos_right hn₀).mpr (show (82 / 10 : ℝ) + 5 / 4 ≤ 10 by norm_num)
    rw [add_div] at hden
    linarith [(abs_le.mp hh).2, (abs_le.mp hh₀).1]
  have hQuad := mul_le_mul_of_nonneg_left hD (show 0 ≤ a / n ^ 2 by positivity)
  have hQuad' : (a / n ^ 2) * (10 / n) ≤ 10 / n ^ 3 := by
    calc
      _ ≤ (1 / n ^ 2) * (10 / n) := by gcongr
      _ = _ := by rw [div_mul_div_comm, one_mul, ← pow_succ]
  have hNum : 0 < 1 / 5 - (13 : ℝ) / n - 10 / n ^ 3 := by
    have h1 : (13 : ℝ) / n ≤ 13 / 155 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
    have h2 : (10 : ℝ) / n ^ 3 ≤ 10 / 155 ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by gcongr)
    linarith
  have hScale : (42 / 10 : ℝ) / (13 / 20) / n + 6 / n ≤ 13 / n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hn₀.le
  change -(complexBetaOscillatoryK t k 0).re * ((n + t) / n) +
      (complexBetaOscillatoryL t k 0).im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k 0).re <
    P.im / (n * Real.sin u) - (a / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re
  have hQuadBound := hQuad.trans hQuad'
  rw [mul_sub] at hQuadBound
  rw [neg_div] at hP
  linarith only [hMain, hP, hB, hQuadBound, hNum, hScale]

private theorem sin_ge_ten_elevenths_mul {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 73 / 100) :
    (10 / 11) * u ≤ Real.sin u := by
  have hsq : u ^ 2 ≤ (73 / 100 : ℝ) ^ 2 := by gcongr
  have h := mul_le_mul_of_nonneg_right hsq hu
  linarith [Real.sin_ge_sub_cube hu]

/-- The reviewed gain on the second short arc in the normalization by `A^2 t ρ`. -/
theorem normalizedBetaOscillatory_sub_endpoint_ge_of_second_short_arc {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k)
    (hu : 2 / ((k : ℝ) + 2 + t) ≤ u) (hu' : u ≤ 73 / 100) :
    let n : ℝ := (k : ℝ) + 2
    9 / 100 - 12 / n - (5 / 2) / n ^ 3 ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let A := (complexBetaOscillatoryK t k 0).re
  let a := t * betaRho t k
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hu₀ : 0 < u := (div_pos (by norm_num) hm).trans_le hu
  have hs := Real.sin_pos_of_pos_of_lt_pi hu₀ (by linarith [Real.pi_gt_three])
  have hA : 1 / 5 < A := (complexBetaOscillatoryK_zero ht ht₁ hk).2
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hmain : (9 / 100 : ℝ) ≤ A * ((m - Real.sin (m * u) / Real.sin u) / n) := by
    have hmu : 2 ≤ m * u := by rw [mul_comm]; exact (div_le_iff₀ hm).mp hu
    have hh := mul_le_mul_of_nonneg_left (sin_ge_ten_elevenths_mul hu₀.le hu') hm.le
    have hratio : Real.sin (m * u) / Real.sin u ≤ (11 / 20) * m := by
      apply (div_le_iff₀ hs).mpr
      exact (Real.sin_le_one _).trans (by linarith only [hh, hmu])
    have hgain : (9 / 20 : ℝ) ≤ (m - Real.sin (m * u) / Real.sin u) / n := by
      apply (le_div_iff₀ hn).mpr
      dsimp [m] at hratio ⊢
      linarith
    calc
      _ = (1 / 5 : ℝ) * (9 / 20) := by norm_num
      _ ≤ _ := mul_le_mul hA.le hgain (by norm_num) (by linarith)
  have hU : ‖(u : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hu₀.le]; linarith
  obtain ⟨hL, hJ⟩ := norm_complexBetaOscillatoryQuotients_disk ht ht₁ hk hU
  obtain ⟨hL₀, hJ₀⟩ := norm_complexBetaOscillatoryQuotients_disk ht ht₁ hk (z := 0) (by simp)
  let P := complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)
  have hP : ‖P‖ ≤ 6 := by
    dsimp only [P]
    rw [norm_mul, norm_complexBetaAngle_real, one_mul]
    exact hL.le
  have hcross : -(12 / n) ≤ (P.im - (complexBetaOscillatoryL t k 0).im) / n := by
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ hn.le
    linarith only [(abs_le.mp ((abs_im_le_norm P).trans hP)).1,
      (im_le_norm _).trans hL₀.le]
  have hj : (complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re ≤ (5 / 2) / n := by
    have hb := (abs_le.mp ((abs_re_le_norm _).trans hJ)).2
    have hb₀ := (abs_le.mp ((abs_re_le_norm _).trans hJ₀)).1
    have he : (5 / 2 : ℝ) / n = (5 / 4) / n + (5 / 4) / n := by
      rw [← add_div]
      norm_num
    rw [he]
    linarith only [hb, hb₀]
  have hquad : (a / n ^ 2) * ((complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re) ≤ (5 / 2) / n ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    calc
      _ ≤ (1 / n ^ 2) * ((5 / 2) / n) := by gcongr
      _ = _ := by rw [div_mul_div_comm, one_mul, ← pow_succ]
  rw [normalizedBetaOscillatory_eq_centered (complexBetaOscillatoryK_zero ht ht₁ hk).1
    hu₀.ne' hs.ne']
  change _ ≤ -A * ((Real.sin (m * u) / Real.sin u) / n) + P.im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re -
    (-A * (m / n) + (complexBetaOscillatoryL t k 0).im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k 0).re)
  rw [sub_div, mul_sub] at hmain
  rw [sub_div] at hcross
  rw [mul_sub] at hquad
  linarith only [hmain, hcross, hquad]

private theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (v : ℝ) := 1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v
  have hd (v : ℝ) : HasDerivAt f (Real.sin v - (v - v ^ 3 / 6)) v := by
    unfold f
    convert ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_pow 2 v).div_const 2) |>.add
      ((hasDerivAt_pow 4 v).div_const 24) |>.sub (Real.hasDerivAt_cos v)) using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).hasDerivWithinAt)
    intro v hv
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hv))
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  simpa [f] using h

private theorem sin_le_cubic_of_le_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    Real.sin x ≤ x - (2 / 15) * x ^ 3 := by
  let f (v : ℝ) := v - v ^ 3 / 6 + v ^ 5 / 120 - Real.sin v
  have hd (v : ℝ) :
      HasDerivAt f (1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v) v := by
    unfold f
    convert ((hasDerivAt_id v).fun_sub ((hasDerivAt_pow 3 v).div_const 6) |>.add
      ((hasDerivAt_pow 5 v).div_const 120) |>.sub (Real.hasDerivAt_sin v)) using 1
    · ext w
      rfl
    · norm_num
      ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).hasDerivWithinAt)
    intro v hv
    exact sub_nonneg.mpr (cos_le_quartic (interior_subset hv))
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  have hx2 : x ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
  have hs : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x := by simpa [f] using h
  nlinarith only [hs, mul_le_mul_of_nonneg_right hx2 (show 0 ≤ x ^ 3 by positivity)]

private theorem oscillatory_sine_gain {n m u : ℝ} (hn : 155 ≤ n) (hm : n ≤ m)
    (hu : 0 < u) (hu' : m * u ≤ 2) :
    (13 / 100) * n ^ 2 * u ^ 2 ≤ (m - Real.sin (m * u) / Real.sin u) / n := by
  have hn₀ : 0 < n := by linarith
  have hm₀ : 0 < m := hn₀.trans_le hm
  have huπ : u < Real.pi := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ m by linarith) hu.le
    linarith [Real.pi_gt_three]
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have h₁ := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hu.le) hm₀.le
  have h₂ := sin_le_cubic_of_le_two (mul_nonneg hm₀.le hu.le) hu'
  have hcoef : (13 / 100) * n ^ 2 * n ≤ m * ((2 / 15) * m ^ 2 - 1 / 6) := by
    have hsq : (155 : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have h : (13 / 100) * n ^ 2 ≤ (2 / 15) * m ^ 2 - 1 / 6 := by
      have hnm : n ^ 2 ≤ m ^ 2 := by gcongr
      linarith
    calc
      _ ≤ ((2 / 15) * m ^ 2 - 1 / 6) * m :=
        mul_le_mul h hm hn₀.le ((by positivity : 0 ≤ (13 / 100) * n ^ 2).trans h)
      _ = _ := mul_comm _ _
  apply (le_div_iff₀ hn₀).mpr
  have hupper := mul_le_mul_of_nonneg_left (Real.sin_le hu.le)
    (show 0 ≤ (13 / 100) * n ^ 2 * u ^ 2 * n by positivity)
  have hprod := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ u ^ 3 by positivity)
  have he : (m - Real.sin (m * u) / Real.sin u) * Real.sin u =
      m * Real.sin u - Real.sin (m * u) := by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  apply (le_of_mul_le_mul_right ?_ hs)
  rw [he]
  nlinarith only [h₁, h₂, hupper, hprod]

private theorem betaOscillatoryK_neg_real {t u : ℝ} {k : ℕ} (hs : Real.sin u ≠ 0) :
    complexBetaOscillatoryK t k (-(u : ℂ)) =
      conj (complexBetaOscillatoryK t k (u : ℂ)) := by
  let r := complexBetaAngle (u : ℂ)
  let q := complexBetaAngle (-(u : ℂ))
  have hr : r.im ≠ 0 := by
    dsimp [r]
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr hs
  have hrq : conj r = q := conj_complexBetaAngle u
  have hqr : conj q = r := by rw [← hrq, conj_conj]
  have hq : q.im ≠ 0 := by rw [← hrq, conj_im]; exact neg_ne_zero.mpr hr
  have hG (w : ℝ → ℝ) :=
    (betaGRadial_conj_of_im_ne_zero t k hq w).trans
      (congrArg (fun z => normalizedBetaGRadial t k z (fun s => (w s : ℂ))) hqr)
  have hH (w : ℝ → ℝ) :=
    (betaHRadial_conj_of_im_ne_zero t k hr w).trans
      (congrArg (fun z => normalizedBetaHRadial t k z (fun s => (w s : ℂ))) hrq)
  have hG₁ := hG (fun _ => 1)
  have hG₂ := hG (fun s => 1 - s)
  have hH₁ := hH (fun _ => 1)
  have hH₂ := hH (fun s => 1 - s)
  simp only [ofReal_one, ofReal_sub] at hG₁ hG₂ hH₁ hH₂
  simp only [complexBetaOscillatoryK, complexBetaOscillatoryH, neg_neg, map_sub, map_mul,
    map_add, map_one, conj_ofReal]
  change _ = conj (normalizedBetaHRadial t k r (fun _ => 1)) *
    (1 + (t : ℂ) * conj (normalizedBetaGRadial t k q (fun s => 1 - (s : ℂ)))) -
    conj (normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))) *
    (1 + (t : ℂ) * conj (normalizedBetaGRadial t k q (fun _ => 1)))
  rw [hG₁, hG₂, hH₁, hH₂]

private theorem betaOscillatoryL_neg_real {t u : ℝ} {k : ℕ}
    (hK₀ : (complexBetaOscillatoryK t k 0).im = 0) (hu : u ≠ 0) (hs : Real.sin u ≠ 0) :
    complexBetaOscillatoryL t k (-(u : ℂ)) =
      -conj (complexBetaOscillatoryL t k (u : ℂ)) := by
  have hK : conj (complexBetaOscillatoryK t k 0) = complexBetaOscillatoryK t k 0 := by
    apply Complex.ext <;> simp [hK₀]
  have hz := ofReal_ne_zero.mpr hu
  unfold complexBetaOscillatoryL
  rw [dslope_div_sin_eq_quotient _ (neg_ne_zero.mpr hz), dslope_div_sin_eq_quotient _ hz,
    Complex.sin_neg, betaOscillatoryK_neg_real hs, map_div₀, map_sub, hK, ← ofReal_sin,
    conj_ofReal, div_neg]

private theorem betaOscillatoryJ_even (t : ℝ) (k : ℕ) :
    Function.Even (complexBetaOscillatoryJ t k) := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  rw [betaOscillatoryJ_eq_quotient t k (neg_ne_zero.mpr hz), betaOscillatoryJ_eq_quotient t k hz,
    Complex.sin_neg, betaQuadraticNumerator, betaQuadraticNumerator, neg_neg, ← neg_sub,
    neg_div, neg_div_neg_eq]

private theorem abs_sub_le_sq_of_hasDerivAt {f f' f'' : ℝ → ℝ} {u B : ℝ} (hu : 0 ≤ u)
    (hf : ∀ v ∈ Icc 0 u, HasDerivAt f (f' v) v)
    (hf' : ∀ v ∈ Icc 0 u, HasDerivAt f' (f'' v) v)
    (hzero : f' 0 = 0) (hf'' : ∀ v ∈ Icc 0 u, |f'' v| ≤ B) :
    |f u - f 0| ≤ (B / 2) * u ^ 2 := by
  have hf'_abs (v : ℝ) (hv : v ∈ Icc 0 u) : |f' v| ≤ B * v := by
    have hsub : Icc 0 v ⊆ Icc 0 u := Icc_subset_Icc_right hv.2
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun w hw => (hf' w (hsub hw)).hasDerivWithinAt)
      (fun w hw => by simpa [Real.norm_eq_abs] using hf'' w (hsub (Ico_subset_Icc_self hw)))
      v (right_mem_Icc.mpr hv.1)
    simpa [hzero, Real.norm_eq_abs, abs_of_nonneg hv.1] using h
  have hmon (c : ℝ) (hc : |c| ≤ 1) :
      MonotoneOn (fun v => (B / 2) * v ^ 2 + c * f v) (Icc 0 u) := by
    have hd (v : ℝ) (hv : v ∈ Icc 0 u) :
        HasDerivAt (fun w => (B / 2) * w ^ 2 + c * f w) (B * v + c * f' v) v := by
      convert (((hasDerivAt_pow 2 v).const_mul (B / 2)).add ((hf v hv).const_mul c)) using 1
      ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).hasDerivWithinAt)
    intro v hv
    have hprod : |c * f' v| ≤ B * v := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hf'_abs v (interior_subset hv))
    linarith only [(abs_le.mp hprod).1]
  have hpos := hmon 1 (by norm_num) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hneg := hmon (-1) (by norm_num) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  norm_num at hpos hneg
  exact abs_le.mpr ⟨by linarith only [hpos], by linarith only [hneg]⟩

private theorem abs_sub_le_sq_of_complex_deriv {F : ℂ → ℂ} {u B : ℝ}
    (hu : 0 ≤ u) (hmem : ∀ v ∈ Icc 0 u, (v : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi / 2))
    (hF : DifferentiableOn ℂ F (Metric.ball 0 (Real.pi / 2)))
    (P : ℂ →L[ℝ] ℝ) (hP : ∀ z : ℂ, |P z| ≤ ‖z‖)
    (heven : (fun v : ℝ => P (F (-(v : ℂ)))) =ᶠ[𝓝 0] fun v : ℝ => P (F (v : ℂ)))
    (hB : ∀ v ∈ Icc 0 u, ‖iteratedDeriv 2 F (v : ℂ)‖ ≤ B) :
    |P (F (u : ℂ)) - P (F 0)| ≤ (B / 2) * u ^ 2 := by
  have hd (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt (fun w : ℝ => P (F (w : ℂ))) (P (deriv F (v : ℂ))) v :=
    P.hasFDerivAt.comp_hasDerivAt _ ((hF.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem v hv))).hasDerivAt.comp_ofReal)
  have hd' (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt (fun w : ℝ => P (deriv F (w : ℂ))) (P (iteratedDeriv 2 F (v : ℂ))) v := by
    have h := ((hF.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem v hv))).hasDerivAt.comp_ofReal
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero,
      Function.comp_def] using P.hasFDerivAt.comp_hasDerivAt v h
  have hzero := hd 0 (left_mem_Icc.mpr hu)
  have hneg := (show HasDerivAt _ _ (-(0 : ℝ)) from by simpa only [neg_zero] using hzero).comp
    (0 : ℝ) (hasDerivAt_neg' 0)
  have hneg' : HasDerivAt (fun w : ℝ => P (F (w : ℂ))) (-(P (deriv F 0))) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ heven.symm
    simpa only [Function.comp_def, ofReal_neg, ofReal_zero, mul_neg, mul_one] using hneg
  have h₀ : P (deriv F 0) = 0 := by
    have h := hzero.deriv
    rw [ofReal_zero, hneg'.deriv] at h
    linarith
  simpa only [ofReal_zero] using
    abs_sub_le_sq_of_hasDerivAt hu hd hd' (by simpa only [ofReal_zero] using h₀)
      (fun v hv => (hP _).trans (hB v hv))

private theorem norm_iteratedDeriv_phase_mul_le {F : ℂ → ℂ} {m v : ℝ} (hm : 0 ≤ m)
    (hF : ContDiffAt ℂ 2 F (v : ℂ)) (h₀ : ‖F (v : ℂ)‖ ≤ 6)
    (h₁ : ‖deriv F (v : ℂ)‖ ≤ 12) (h₂ : ‖iteratedDeriv 2 F (v : ℂ)‖ ≤ 48) :
    ‖iteratedDeriv 2 (fun z => complexBetaAngle ((m : ℂ) * z) * F z) (v : ℂ)‖ ≤
      6 * m ^ 2 + 24 * m + 48 := by
  let c : ℂ := -(m : ℂ) * I
  let A (z : ℂ) := exp (c * z)
  have he (z : ℂ) : complexBetaAngle ((m : ℂ) * z) = A z := by
    unfold complexBetaAngle A c
    congr 1
    ring
  simp_rw [he]
  have hd (z : ℂ) : HasDerivAt A (c * A z) z := by
    have h := ((hasDerivAt_id z).const_mul c).cexp
    simpa only [A, id_eq, one_mul, mul_comm c] using h
  have hda : deriv A = fun z => c * A z := funext fun z => (hd z).deriv
  have hdd : iteratedDeriv 2 A (v : ℂ) = c * (c * A (v : ℂ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hda]
    exact ((hd _).const_mul c).deriv
  have hc : ‖c‖ = m := by simp [c, norm_real, Real.norm_of_nonneg hm]
  have hA : ‖A (v : ℂ)‖ = 1 := by
    rw [← he, ← ofReal_mul, norm_complexBetaAngle_real]
  have hAd : ContDiffAt ℂ 2 A (v : ℂ) := by unfold A; fun_prop
  have hform := iteratedDeriv_fun_mul hAd hF
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hda, hdd] at hform
  rw [hform]
  refine (norm_add_le _ _).trans ?_
  have hfirst := norm_add_le
    (A (v : ℂ) * iteratedDeriv 2 F (v : ℂ))
    (2 * (c * A (v : ℂ)) * deriv F (v : ℂ))
  refine (add_le_add hfirst le_rfl).trans ?_
  simp only [norm_mul, hA, hc, norm_ofNat, mul_one, one_mul]
  calc
    _ ≤ 48 + 2 * m * 12 + m * m * 6 := by gcongr
    _ = _ := by ring

/-- The reviewed quadratic gain on the first short arc in the normalization by `A^2 t ρ`. -/
theorem normalizedBetaOscillatory_sub_endpoint_ge_of_first_short_arc {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 2 / ((k : ℝ) + 2 + t)) :
    let n : ℝ := (k : ℝ) + 2
    u ^ 2 * ((26 / 1000) * n ^ 2 - (7 / 2) * n - 5 / n ^ 3) ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let A := (complexBetaOscillatoryK t k 0).re
  let a := t * betaRho t k
  let L := complexBetaOscillatoryL t k
  let J := complexBetaOscillatoryJ t k
  let F (z : ℂ) := complexBetaAngle ((m : ℂ) * z) * L z
  have hn : 155 ≤ n := by dsimp [n]; exact_mod_cast (show 155 ≤ k + 2 by omega)
  have hn₀ : 0 < n := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hm₁ : m ≤ n + 1 := by dsimp [m]; linarith
  have hu₁ : u < 1 := hu'.trans_lt ((div_lt_iff₀ hm).mpr (by dsimp [m]; linarith))
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_gt_three])
  have hK := complexBetaOscillatoryK_zero ht ht₁ hk
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hL := differentiableOn_dslope_div_sin
    (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
  have hJ : DifferentiableOn ℂ J (Metric.ball 0 (Real.pi / 2)) :=
    differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 (Real.pi / 2)) := by
    apply DifferentiableOn.mul _ hL
    unfold complexBetaAngle
    fun_prop
  have hnorm (v : ℝ) (hv : v ∈ Icc 0 u) : ‖(v : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hv.1]
    exact hv.2.trans hu₁.le
  have hmem (v : ℝ) (hv : v ∈ Icc 0 u) : (v : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hnorm v hv).trans_lt (by linarith [Real.pi_gt_three])
  have hFeven : (fun v : ℝ => (F (-(v : ℂ))).im) =ᶠ[𝓝 0] fun v : ℝ => (F (v : ℂ)).im := by
    filter_upwards [Ioo_mem_nhds (show -Real.pi < 0 by linarith [Real.pi_pos])
      Real.pi_pos] with v hv
    by_cases hv₀ : v = 0
    · simp [hv₀]
    have hsv : Real.sin v ≠ 0 := fun h =>
      hv₀ ((Real.sin_eq_zero_iff_of_lt_of_lt hv.1 hv.2).mp h)
    have hphase : complexBetaAngle ((m : ℂ) * -(v : ℂ)) =
        conj (complexBetaAngle ((m : ℂ) * (v : ℂ))) := by
      rw [mul_neg, ← ofReal_mul, conj_complexBetaAngle]
    unfold F L
    rw [hphase, betaOscillatoryL_neg_real hK.1 hv₀ hsv, mul_neg, ← map_mul, neg_im, conj_im,
      neg_neg]
  have hF₂ (v : ℝ) (hv : v ∈ Icc 0 u) : ‖iteratedDeriv 2 F (v : ℂ)‖ ≤ 7 * n ^ 2 := by
    have hLat : ContDiffAt ℂ 2 L (v : ℂ) :=
      (hL.analyticOnNhd Metric.isOpen_ball _ (hmem v hv)).contDiffAt
    obtain ⟨h₁, h₂, _⟩ :=
      norm_complexBetaOscillatory_derivatives ht ht₁ hk hv.1 (hv.2.trans hu')
    have h₀ := (norm_complexBetaOscillatoryQuotients_disk ht ht₁ hk (hnorm v hv)).1.le
    refine (norm_iteratedDeriv_phase_mul_le hm.le hLat h₀ h₁ h₂).trans ?_
    have hsq : m ^ 2 ≤ (n + 1) ^ 2 := by gcongr
    nlinarith only [hsq, hm₁, mul_nonneg (show 0 ≤ n - 155 by linarith) (show 0 ≤ n by linarith),
      hn]
  have hFdiff := abs_sub_le_sq_of_complex_deriv hu.le hmem hF imCLM abs_im_le_norm hFeven hF₂
  have hJdiff := abs_sub_le_sq_of_complex_deriv hu.le hmem hJ reCLM abs_re_le_norm
    (Filter.Eventually.of_forall fun v : ℝ =>
      congrArg Complex.re (betaOscillatoryJ_even t k (v : ℂ)))
    (fun v hv => (norm_complexBetaOscillatory_derivatives ht ht₁ hk hv.1 (hv.2.trans hu')).2.2)
  have hmain : (26 / 1000) * n ^ 2 * u ^ 2 ≤ A * ((m - Real.sin (m * u) / Real.sin u) / n) := by
    have hmu : m * u ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hu'
    have h := oscillatory_sine_gain hn (by dsimp [m]; linarith) hu hmu
    calc
      _ = (1 / 5 : ℝ) * ((13 / 100) * n ^ 2 * u ^ 2) := by ring
      _ ≤ _ := mul_le_mul hK.2.le h (by positivity)
        (by change 0 ≤ A; linarith [show 1 / 5 < A from hK.2])
  have hF₀ : F 0 = L 0 := by simp [F, complexBetaAngle]
  have hF₁ : -(7 / 2) * n * u ^ 2 ≤ ((F (u : ℂ)).im - (L 0).im) / n := by
    apply (le_div_iff₀ hn₀).mpr
    have h : |(F (u : ℂ)).im - (L 0).im| ≤ (7 * n ^ 2 / 2) * u ^ 2 := by
      simpa only [imCLM_apply, hF₀] using hFdiff
    convert (abs_le.mp h).1 using 1
    ring
  have hJ₁ : (a / n ^ 2) * ((J (u : ℂ)).re - (J 0).re) ≤ (5 / n ^ 3) * u ^ 2 := by
    have h : |(J (u : ℂ)).re - (J 0).re| ≤ (10 / n / 2) * u ^ 2 := by
      simpa only [reCLM_apply] using hJdiff
    calc
      _ ≤ (a / n ^ 2) * ((10 / n / 2) * u ^ 2) := by
        gcongr
        exact (abs_le.mp h).2
      _ ≤ (1 / n ^ 2) * ((10 / n / 2) * u ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  rw [normalizedBetaOscillatory_eq_centered hK.1 hu.ne' hs.ne']
  dsimp only
  rw [ofReal_mul]
  change _ ≤ -A * ((Real.sin (m * u) / Real.sin u) / n) + (F (u : ℂ)).im / n -
      (a / n ^ 2) * (J (u : ℂ)).re -
    (-A * (m / n) + (L 0).im / n - (a / n ^ 2) * (J 0).re)
  rw [sub_div, mul_sub] at hmain
  rw [sub_div] at hF₁
  rw [mul_sub] at hJ₁
  linear_combination hmain + hF₁ + hJ₁

private theorem abs_smooth_error_le_of_nonneg_x {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (53 / 10) * ((1 - t) / k) := by
  let r := complexBetaAngle (u : ℂ)
  let J := fun f => betaRadialMoment f r (fun _ => 1)
  let W := fun f => betaRadialMoment f r (fun s => 1 - (s : ℂ))
  let T := fun f => betaRadialMoment f r (fun s => (s : ℂ))
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  let e := (1 - t) / (k : ℝ)
  let b : ℝ := 23 / 10
  have hk₀ : 0 < k := by omega
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hs' : 33 / 50 ≤ Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 33 / 50 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  have hr : r.im ≠ 0 := by
    dsimp [r]
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr hs.ne'
  have hUnit : ‖r‖ = 1 := norm_complexBetaAngle_real u
  have hslit (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ((s : ℂ) * r).re ∨ ((s : ℂ) * r).im ≠ 0 := by
    rcases hs.eq_or_lt with h | h
    · simp [← h]
    · exact .inr (by simpa [mul_im] using mul_ne_zero h.ne' hr)
  have hden (s : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + (s : ℂ) * r‖ := by
    rw [mul_comm]
    exact radial_denominator_of_real_angle hc s
  have hden' (s a : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + (s : ℂ) * r * (a : ℂ)‖ := by
    rw [mul_right_comm, ← ofReal_mul]
    exact hden (s * a)
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ) * r‖ = s := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs, hUnit, mul_one]
  have hη (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖η ((s : ℂ) * r)‖ ≤ b * e * s := by
    have h := norm_normalizedBetaError_le_of_radial_denominator ht ht₁ hk₀ (hslit s hs.1)
      (by norm_num) (by norm_num) (fun a _ => hden' s a)
    rw [hnorm s hs.1] at h
    refine h.trans ?_
    change e * (s / ‖1 + (s : ℂ) * r‖ / (33 / 50)) ≤ b * e * s
    calc
      _ ≤ e * (s / (33 / 50) / (33 / 50)) := by
        gcongr
        · exact hs.1
        · exact hden s
      _ = (1 / (33 / 50 : ℝ) ^ 2) * e * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num [b]) he) hs.1
  have hprofile (p s : ℝ) (hp : -2 ≤ p) (hp₀ : p ≤ 0) :
      ‖(1 + (s : ℂ) * r) ^ (p : ℂ)‖ ≤ (33 / 50 : ℝ) ^ p := by
    rw [norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (hden s) hp₀
  have hL (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : ‖L ((s : ℂ) * r)‖ ≤ 152 / 100 := by
    refine (hprofile (t - 1) s (by linarith) (by linarith)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (33 / 50 : ℝ))
      (by norm_num) (show (-1 : ℝ) ≤ t - 1 by linarith)).trans ?_
    rw [Real.rpow_neg_one]
    norm_num
  have hLd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖L ((s : ℂ) * r) - 1‖ ≤ (b * (1 - t)) * s := by
    have hPr := radial_cpow_primitive (hslit s hs.1) (t - 1)
    change _ = L ((s : ℂ) * r) - 1 at hPr
    rw [← hPr, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ht₁), neg_sub, hnorm s hs.1]
    have hM : ‖betaRadialMoment (limitingBetaG (t - 1)) ((s : ℂ) * r) (fun _ => 1)‖ ≤ b := by
      apply (norm_radial_moment_le (w := fun _ => 1) (B := fun _ => b)
        continuous_const continuous_const (by simp) ?_).trans_eq (by simp)
      intro v _
      unfold limitingBetaG
      rw [← mul_assoc, ← ofReal_mul]
      refine (hprofile (t - 1 - 1) (v * s) (by linarith) (by linarith)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (33 / 50 : ℝ))
        (by norm_num) (show (-2 : ℝ) ≤ t - 1 - 1 by linarith)).trans ?_
      rw [Real.rpow_neg (by norm_num : 0 ≤ (33 / 50 : ℝ))]
      norm_num [b]
    calc
      _ ≤ (1 - t) * s * b := mul_le_mul_of_nonneg_left hM (mul_nonneg hδ hs.1)
      _ = _ := by ring
  obtain ⟨hJL, _, hCenter⟩ := norm_limiting_moments_of_bounds (.inr hr) hL hLd
  have hw : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
  have hw₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have he' : Continuous (fun s : ℝ => b * e * s) := continuous_id.const_mul _
  have hJη : ‖J η‖ ≤ b * e / 2 := by
    have h := norm_radial_moment_le (w := fun _ => 1) continuous_const he' (by simp) hη
    simp only [one_mul] at h
    rw [show (∫ s : ℝ in 0..1, b * e * s) = b * e * (∫ s : ℝ in 0..1, s) from
      intervalIntegral.integral_const_mul (b * e) id, integral_id] at h
    exact h.trans_eq (by norm_num; ring)
  have hWη : ‖W η‖ ≤ b * e / 6 := by
    have h := norm_radial_moment_le hw he' hw₀ hη
    rw [show (fun s : ℝ => (1 - s) * (b * e * s)) = fun s => (b * e) * (s - s ^ 2) by
          funext s
          ring, intervalIntegral.integral_const_mul] at h
    have hInt : (∫ s : ℝ in 0..1, s - s ^ 2) = 1 / 6 := by
      rw [intervalIntegral.integral_sub
        (f := fun s : ℝ => s) (g := fun s : ℝ => s ^ 2)
        (continuous_id.intervalIntegrable (μ := volume) 0 1)
        ((continuous_id.pow 2).intervalIntegrable (μ := volume) 0 1), integral_id, integral_pow]
      norm_num
    rw [hInt] at h
    norm_num at h
    simpa only [W, ofReal_sub, ofReal_one] using h.trans_eq (by ring)
  have hTη : ‖T η‖ ≤ b * e / 3 := by
    have h := norm_radial_moment_le (w := fun s => s) continuous_id he' (fun _ hs => hs.1) hη
    rw [show (fun s : ℝ => s * (b * e * s)) = fun s => (b * e) * s ^ 2 by
          funext s
          ring, intervalIntegral.integral_const_mul, integral_pow] at h
    norm_num at h
    exact h.trans_eq (by ring)
  have hWg : ‖W g‖ ≤ (154 / 100) / 2 := by
    have h := norm_radial_moment_le hw (continuous_const (y := (154 / 100 : ℝ))) hw₀
      (fun s hs' => norm_oscillatoryG_radial_real ht ht₁ hk hs.ne' hc hs')
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h
    simpa only [W, ofReal_sub, ofReal_one, mul_comm, div_eq_mul_inv, one_mul] using h
  have hEInt := radial_error_integrable_of_bound ht ht₁ (.inr hr) (exp_ne_zero _)
    (B := b * e) (fun s hsv => (hη s (Ioo_subset_Icc_self hsv)).trans
      (mul_le_of_le_one_right (by positivity) hsv.2.le))
  have hExact := smooth_error_eq_of_radial_integrable ht ht₁ hs.ne' (.inr hr) hEInt
  let A := r * T η
  let B := J η * conj (W g)
  let E := d * J L * conj (W η)
  let F := (t : ℂ) * d * (d - 1) * (J L * conj (W L) - (1 / 2 : ℂ))
  have hd : ‖d‖ ≤ 1 := by
    dsimp [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hA : ‖A‖ ≤ b * e / 3 := by simpa [A, hUnit] using hTη
  have hB : ‖B‖ ≤ (b * e / 2) * ((154 / 100) / 2) := by
    simp only [B, norm_mul, norm_conj]
    gcongr
  have hE : ‖E‖ ≤ (152 / 100) * (b * e / 6) := by
    simp only [E, norm_mul, norm_conj]
    have h := mul_le_mul hd hJL (norm_nonneg _) zero_le_one
    rw [one_mul] at h
    exact mul_le_mul h hWη (norm_nonneg _) (by norm_num)
  have hF : ‖F‖ ≤ (152 / 400 + 1 / 6) * b * e := by
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((152 / 100 / 4 + 1 / 6) * (b * (1 - t))) :=
        mul_le_mul (betaD_sub_one_bound ht ht₁ hk₀) hCenter (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [e]; ring
  have hIm :
      (A + (t : ℂ) * (B + E) + (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im =
        (A + (t : ℂ) * (B + E) + F).im := by
    have hReal : ((t : ℂ) * d * (d - 1) * (1 / 2 : ℂ)).im = 0 := by
      dsimp only [d]
      have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hh, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ofReal_im]
    rw [show (t : ℂ) * d * (d - 1) * (J L * conj (W L)) =
      F + (t : ℂ) * d * (d - 1) * (1 / 2 : ℂ) by dsimp only [F]; ring,
      ← add_assoc, add_im, hReal, add_zero]
  change _ = Neg.neg (A + (t : ℂ) * (B + E) +
    (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u at hExact
  rw [hExact, hIm, abs_div, abs_neg, abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  have hProd : ‖(t : ℂ) * (B + E)‖ ≤ ‖B‖ + ‖E‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht₁.le).trans (norm_add_le _ _)
  have hAB : ‖A + (t : ℂ) * (B + E)‖ ≤ ‖A‖ + (‖B‖ + ‖E‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl hProd)
  have hBound := (abs_im_le_norm (A + (t : ℂ) * (B + E) + F)).trans
    ((norm_add_le _ _).trans (add_le_add hAB le_rfl))
  change _ ≤ (53 / 10) * e * Real.sin u
  dsimp only [b] at hA hB hE hF
  linarith only [hBound, hA, hB, hE, hF, he,
    mul_le_mul_of_nonneg_left hs' (show 0 ≤ (53 / 10) * e by positivity)]

private theorem angle_le_of_three_quarters_le_cos {u : ℝ} (huπ : u ≤ Real.pi)
    (hc : 3 / 4 ≤ Real.cos u) : u ≤ 73 / 100 := by
  by_contra! h
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) huπ h
  have hlim := cos_le_quartic (x := 73 / 100) (by norm_num)
  linarith

private theorem normalizedBetaOscillatoryAtZero_lt_of_cos_ge {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k)
    (hu : 0 < u) (huπ : u < Real.pi) (hc : -(3 / 4) ≤ Real.cos u) :
    normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  let n : ℝ := (k : ℝ) + 2
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 155 ≤ n := by dsimp [n]; linarith
  have hn₀ : 0 < n := by linarith
  have hn₃ : (155 : ℝ)^3 ≤ n^3 := by gcongr
  by_cases hleft : 3 / 4 ≤ Real.cos u
  · have hshort := angle_le_of_three_quarters_le_cos huπ.le hleft
    apply sub_pos.mp
    rcases le_total u (2 / (n + t)) with h | h
    · refine (mul_pos (sq_pos_of_pos hu) ?_).trans_le
        (normalizedBetaOscillatory_sub_endpoint_ge_of_first_short_arc ht ht₁ hk hu h)
      have h1 : (1 / 2 : ℝ) ≤ (26 / 1000) * n - 7 / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hn₀.le
      have h3 : (5 : ℝ) / n ^ 3 ≤ 5 / 155 ^ 3 := by gcongr
      nlinarith only [hn, h2, h3]
    · refine lt_of_lt_of_le ?_
        (normalizedBetaOscillatory_sub_endpoint_ge_of_second_short_arc ht ht₁ hk h hshort)
      have h1 : (12 : ℝ) / n ≤ 12 / 155 := by gcongr
      have h2 : (5 / 2 : ℝ) / n ^ 3 ≤ (5 / 2) / 155 ^ 3 := by gcongr
      linarith
  · exact normalizedBetaOscillatoryAtZero_lt_of_middle_arc ht ht₁ hk hu huπ
      (abs_le.mpr ⟨hc, le_of_not_ge hleft⟩)

private theorem smooth_gain_of_error_bound {t x b c D : ℝ} {k : ℕ}
    (ht : 0 < t) (ht₁ : t < 1) (hk : 153 ≤ k) (hx : -1 < x)
    (hb : 0 ≤ b) (hbudget : c ≤ 153 * ((154 / 155) * b - 1 / 5000))
    (hcoef : 0 ≤ (154 / 155) * b - 1 / 5000)
    (hsec : b * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1))
    (hD : |D| ≤ c * ((1 - t) / (k : ℝ)) * (x + 1)) :
    (1 / 5000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) + D := by
  have hξ : 0 < x + 1 := by linarith
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hkR : (153 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hd : (154 / 155 : ℝ) ≤ betaD t k := by
    refine le_trans ?_ (beta_normalizer_bounds t ht ht₁ k).1.le
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hs := (le_div_iff₀ hξ).mp hsec
  have hmain : (154 / 155) * (b * (1 - t) * (x + 1)) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) :=
    mul_le_mul hd hs (by positivity) (by linarith)
  have hc : c / (k : ℝ) ≤ (154 / 155) * b - 1 / 5000 := by
    apply (div_le_iff₀ hk₀).mpr
    rw [mul_comm]
    exact hbudget.trans (mul_le_mul_of_nonneg_right hkR hcoef)
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le
  have herr' : c * ((1 - t) / (k : ℝ)) * (x + 1) ≤
      ((154 / 155) * b - 1 / 5000) * (1 - t) * (x + 1) := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc, mul_right_comm c] using herr
  have h := (abs_le.mp (hD.trans herr')).1
  linear_combination hmain + h

private theorem normalizedBetaSmoothCorrelation_sub_endpoint_ge {t u : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 153 ≤ k) (hu : 0 < u) (huπ : u < Real.pi)
    (hcos : -(3 / 4) ≤ Real.cos u) :
    (1 / 5000) * (1 - t) * (1 - Real.cos u) ≤
      normalizedBetaSmoothCorrelation t k u -
        (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) := by
  let x := -Real.cos u
  let e := (1 - t) / (k : ℝ)
  let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
  let Δ₀ := normalizedBetaSmoothErrorAtZero t k
  have hx : -1 < x := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl huπ.le hu
    rw [Real.cos_zero] at h
    exact neg_lt_neg h
  have hx' : x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hu.le le_rfl huπ
    rw [Real.cos_pi] at h
    linarith [show x = -Real.cos u from rfl]
  have hξ : x + 1 = 1 - Real.cos u := by dsimp [x]; ring
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsec := (limitingCorrelationIntegral_secant_explicit ht ht₁ hx hx').1
  have hz : |Δ₀| ≤ (94 / 100) * e := (abs_normalizedBetaSmoothErrorAtZero_lt ht ht₁ hk).le
  have hmargin : (1 / 5000) * (1 - t) * (x + 1) ≤
      betaD t k * (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) +
        (Δ - Δ₀) := by
    by_cases hleft : x ≤ -(3 / 4)
    · have hsmall := angle_le_of_three_quarters_le_cos huπ.le (by dsimp [x] at hleft; linarith)
      apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 7 / 120) (c := 879 / 100)
        (by norm_num) (by norm_num) (by norm_num) hsec
      rw [hξ]
      exact abs_normalizedBetaSmoothError_sub_endpoint_le ht ht₁ hk hu hsmall
    · have hleft' : -(3 / 4) ≤ x := (le_of_not_ge hleft)
      by_cases hneg : x ≤ 0
      · obtain ⟨hC₁, hC₂⟩ :=
          abs_smooth_error_lt_on_middle_arcs ht ht₁ hk hu huπ hleft' hneg
        by_cases hhalf : x ≤ -(1 / 2)
        · have hξ₀ : 1 / 4 ≤ x + 1 := by linarith
          have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₁ hhalf).le hz)
          have hmoment := limitingCorrelationIntegral_secant_moments ht ht₁ hx hx'
          have hsec₀ : (218144693 / 3402000000) * (1 - t) ≤
              (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
            refine le_trans ?_ hmoment
            rw [mul_comm (218144693 / 3402000000)]
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith only [hξ₀]
          apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 218144693 / 3402000000) (c := 968 / 100)
            (by norm_num) (by norm_num) (by norm_num) hsec₀
          calc
            _ ≤ (242 / 100) * e := by linarith
            _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x + 1 - 1 / 4 by linarith)]
        · have hξ₀ : 1 / 2 ≤ x + 1 := by linarith
          have hD := (abs_sub Δ Δ₀).trans (add_le_add (hC₂ (le_of_not_ge hhalf)).le hz)
          apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 7 / 120) (c := 548 / 100)
            (by norm_num) (by norm_num) (by norm_num) hsec
          calc
            _ ≤ (274 / 100) * e := by linarith
            _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x + 1 - 1 / 2 by linarith)]
      · have hc : |Real.cos u| ≤ 3 / 4 := abs_le.mpr ⟨hcos, by dsimp [x] at hneg; linarith⟩
        have hD := (abs_sub Δ Δ₀).trans
          (add_le_add (abs_smooth_error_le_of_nonneg_x ht ht₁ hk hu huπ hc) hz)
        apply smooth_gain_of_error_bound ht ht₁ hk hx (b := 7 / 120) (c := 624 / 100)
          (by norm_num) (by norm_num) (by norm_num) hsec
        calc
          _ ≤ (624 / 100) * e := by linarith
          _ ≤ _ := by nlinarith only [mul_nonneg he (show 0 ≤ x by exact le_of_not_ge hneg)]
  rw [← hξ]
  dsimp only [Δ, Δ₀] at hmargin
  linarith only [hmargin]

private theorem Q_div_eq_smooth_add_oscillatory {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : Odd k) (hu : 0 < u) (huπ : u < Real.pi) :
    (Q (1 + t) (k + 2)).eval (-Real.cos u) /
      (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
        normalizedBetaSmoothCorrelation t k u / betaRho t k + normalizedBetaOscillatory t k u := by
  have h := Q_div_eq_normalizedBetaCorrelation t ht ht₁ k hk hu huπ
  have hosc := normalizedBetaOscillatory_eq (t := t) (k := k) hu huπ
  dsimp only at h hosc
  rw [h, hosc]
  unfold normalizedBetaSmoothCorrelation
  ring

private theorem Q_div_at_endpoint_eq {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hkOdd : Odd k) :
    (Q (1 + t) (k + 2)).eval (-1) / (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
      (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) /
        betaRho t k + normalizedBetaOscillatoryAtZero t k := by
  let A := normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k
  have hright : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE 0
  have hArc : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 Real.pi := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds Real.pi_pos)] with u hu huπ
    exact ⟨hu, huπ⟩
  have hL := ((tendsto_analyticLimitingCorrelation_endpoint t ht ht₁).mono_left hright).congr'
    (f₂ := fun u : ℝ => limitingCorrelationIntegral t (-Real.cos u)) (by
      filter_upwards [hArc] with u hu
      rw [analyticLimitingCorrelation_eq_integral t ht ht₁ (θ := Real.pi - u)
        (by simpa only [Real.sin_pi_sub] using (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'),
        Real.cos_pi_sub])
  have hΔ := (tendsto_normalizedBetaSmoothError_endpoint ht ht₁ (show 0 < k by omega)).mono_left
    hright
  have hC := ((hL.const_mul (betaD t k)).add hΔ).congr'
    (f₂ := normalizedBetaSmoothCorrelation t k) (Filter.Eventually.of_forall fun u => by ring)
  have hO := (tendsto_normalizedBetaOscillatory_endpoint ht ht₁ hk).mono_left hright
  have hNormalized := ((hC.div_const (betaRho t k)).add hO).congr'
    (f₂ := fun u : ℝ => (Q (1 + t) (k + 2)).eval (-Real.cos u) / A) (by
      filter_upwards [hArc] with u hu
      exact (Q_div_eq_smooth_add_oscillatory ht ht₁ hkOdd hu.1 hu.2).symm)
  have hCont : Continuous (fun u : ℝ => (Q (1 + t) (k + 2)).eval (-Real.cos u) / A) :=
    ((Q (1 + t) (k + 2)).continuous.comp Real.continuous_cos.neg).div_const _
  have hEval := (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa only [A, Real.cos_zero] using tendsto_nhds_unique hEval hNormalized

/-- For odd degree at least `155`, the Dencil polynomial correlation has its
strict minimum at the left endpoint throughout `[-1, 3/4]`. -/
theorem endpoint_minimum_left_middle_of_large_odd_degree {t x : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 153 ≤ k) (hkOdd : Odd k) (hx : -1 ≤ x) (hx' : x ≤ 3 / 4) :
    (Q (1 + t) (k + 2)).eval (-1) ≤ (Q (1 + t) (k + 2)).eval x ∧
      (-1 < x → (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x) := by
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim⟩
  suffices h : (Q (1 + t) (k + 2)).eval (-1) < (Q (1 + t) (k + 2)).eval x from ⟨h.le, fun _ => h⟩
  let u := Real.arccos (-x)
  have hcos : Real.cos u = -x :=
    Real.cos_arccos (by linarith) (by linarith)
  have hu : 0 < u := Real.arccos_pos.mpr (by linarith)
  have huπ : u < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos' : -(3 / 4) ≤ Real.cos u := by rw [hcos]; linarith
  have hξ : 0 < 1 - Real.cos u := by rw [hcos]; linarith
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2.1
  have hA : 0 < normalizer (1 + t) (k + 2) := by
    unfold normalizer
    push_cast
    rw [show 1 + t + ((k : ℝ) + 2) - 1 = t + k + 2 by ring]
    positivity
  have hScale : 0 < normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k := by positivity
  apply (div_lt_div_iff_of_pos_right hScale).mp
  rw [Q_div_at_endpoint_eq ht ht₁ hk hkOdd, ← neg_neg x, ← hcos,
    Q_div_eq_smooth_add_oscillatory ht ht₁ hkOdd hu huπ]
  have hC := normalizedBetaSmoothCorrelation_sub_endpoint_ge ht ht₁ hk hu huπ hcos'
  have hO := normalizedBetaOscillatoryAtZero_lt_of_cos_ge ht ht₁ hk hu huπ hcos'
  apply add_lt_add _ hO
  apply div_lt_div_of_pos_right _ hρ
  exact sub_pos.mp ((mul_pos (mul_pos (by norm_num) (sub_pos.mpr ht₁)) hξ).trans_le hC)


end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
