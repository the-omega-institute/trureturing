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
      conj (betaRadialMoment (normalizedBetaG t k) r (fun s => 1 - (s : ℂ)))) by ring, hUnit, one_mul]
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

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
