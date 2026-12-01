import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import D5.S3.Weil.Mertens.IntegratedExplicit.WholeFormula
import D5.S3.Weil.ZetaSeam.StatementSeamClosed
import D5.S3.Weil.ZeroData.ActualHeightFourteen
import D5.S3.Analytic.Laplace.MaximalRealPartProjection
import D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic
import D5.S3.Analytic.Laplace.SignedMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Instances.Real.Lemmas

/-! The causal Gamma average transforms each complex exponential by an
explicit change to its exponent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology
open D5.S3.Analytic.Laplace.SignedMoments (moment moment_hasDerivAt)

namespace ScaleGammaSpectralDraft

private theorem gamma_absolute {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => v ^ (a - 1) * Real.exp (-t * v)) (Ici 0) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1) zero_lt_one ht

private theorem gammaMoment_real {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    moment (fun v : ℝ => v ^ (a - 1)) 0 (t : ℂ) =
      (Real.Gamma a : ℂ) * Complex.exp (-(a : ℂ) * Complex.log (t : ℂ)) := by
  have hcast : (∫ v : ℝ in Ioi 0,
      ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ))) =
      (((∫ v : ℝ in Ioi 0, v ^ (a - 1) * Real.exp (-(t * v))) : ℝ) : ℂ) := by
    simp only [neg_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      integral_complex_ofReal]
  simp only [moment, pow_zero, one_mul, integral_Ici_eq_integral_Ioi]
  rw [hcast, Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht,
    Complex.ofReal_mul, Real.rpow_def_of_pos (one_div_pos.mpr ht),
    one_div, Real.log_inv, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    ← Complex.ofReal_log ht.le]
  ring_nf

/-- The Gamma Laplace formula with an arbitrary complex rate in the right half-plane. -/
theorem complex_gamma_laplace {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    (∫ v : ℝ in Ioi 0, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-s * v)) =
      (Real.Gamma a : ℂ) * Complex.exp (-(a : ℂ) * Complex.log s) := by
  let D : Set ℂ := {z | 0 < z.re}
  let f := moment (fun v : ℝ => v ^ (a - 1)) 0
  let g : ℂ → ℂ := fun z => (Real.Gamma a : ℂ) * Complex.exp (-(a : ℂ) * Complex.log z)
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ f D := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hD).mpr
    intro z hz
    have hm : Measurable (fun v : ℝ => v ^ (a - 1)) := by fun_prop
    exact (moment_hasDerivAt hm (fun _ ht => gamma_absolute ha ht)
      (show 0 < z.re from hz) 0).differentiableAt.differentiableWithinAt
  have hG : AnalyticOnNhd ℂ g D := by
    intro z hz
    have hz' : 0 < z.re := hz
    exact analyticAt_const.mul ((analyticAt_const.mul
      (analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz')))).cexp)
  have h₁ : (1 : ℂ) ∈ D := by simp [D]
  have hnear : (1 : ℂ) ∈ closure ({z | f z = g z} \ {(1 : ℂ)}) := by
    apply mem_closure_of_tendsto
      (f := fun t : ℝ => (t : ℂ)) (b := 𝓝[>] (1 : ℝ))
    · simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with t ht
      exact ⟨gammaMoment_real ha (zero_lt_one.trans ht),
        fun he => (ne_of_gt ht) (Complex.ofReal_injective (by simpa using he))⟩
  have heq := hF.eqOn_of_preconnected_of_mem_closure hG
    ((convex_halfSpace_re_gt 0).isPreconnected) h₁ hnear hs
  simpa only [f, g, moment, pow_zero, one_mul, integral_Ici_eq_integral_Ioi] using heq

/-- The scale-dependent law changes the growth exponent of the actual mode. -/
theorem gamma_average_mode {u a : ℝ} (hu : 0 < u) (ha : 0 < a)
    {ρ : ℂ} (hρ : 0 < ρ.re) :
    (∫ v : ℝ in Ioi 0,
      (((Real.Gamma (a * u))⁻¹ * v ^ (a * u - 1) * Real.exp (-v) : ℝ) : ℂ) *
        Complex.exp (ρ * ((u : ℂ) - v))) =
      Complex.exp ((ρ - (a : ℂ) * Complex.log (1 + ρ)) * u) := by
  have hshape := mul_pos ha hu
  have hr : 0 < (1 + ρ).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hΓ : (Real.Gamma (a * u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hshape).ne'
  calc
    _ = ((Real.Gamma (a * u) : ℂ)⁻¹ * Complex.exp (ρ * u)) *
        ∫ v : ℝ in Ioi 0, ((v ^ (a * u - 1) : ℝ) : ℂ) * Complex.exp (-(1 + ρ) * v) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [show ρ * ((u : ℂ) - v) = ρ * u - ρ * v by ring, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg, show -(1 + ρ) * (v : ℂ) = -(v : ℂ) + -(ρ * v) by ring,
        Complex.exp_add]
      ring
    _ = _ := by
      rw [complex_gamma_laplace hshape hr]
      push_cast
      rw [show ((Real.Gamma (a * u) : ℂ)⁻¹ * Complex.exp (ρ * u)) *
          ((Real.Gamma (a * u) : ℂ) *
            Complex.exp (-((a : ℂ) * (u : ℂ)) * Complex.log (1 + ρ))) =
          ((Real.Gamma (a * u) : ℂ)⁻¹ * (Real.Gamma (a * u) : ℂ)) *
            (Complex.exp (ρ * u) *
              Complex.exp (-((a : ℂ) * (u : ℂ)) * Complex.log (1 + ρ))) by ring]
      rw [inv_mul_cancel₀ hΓ, one_mul, ← Complex.exp_add]
      congr 1
      ring

/-- Lower distance bound for the effective spectral exponent on the
right half-plane. In particular distinct zeros cannot merge. -/
theorem effective_exponent_distance {a : ℝ} (ha : 0 ≤ a) {z w : ℂ}
    (hz : 0 < z.re) (hw : 0 < w.re) :
    (1 - a) * ‖w - z‖ ≤
      ‖(w - (a : ℂ) * Complex.log (1 + w)) - (z - (a : ℂ) * Complex.log (1 + z))‖ := by
  let D : Set ℂ := {s | 0 < s.re}
  let f : ℂ → ℂ := fun s => Complex.log (1 + s)
  have hD : Convex ℝ D := convex_halfSpace_re_gt 0
  have hder (s : ℂ) (hs : s ∈ D) : HasDerivWithinAt f (1 + s)⁻¹ D s := by
    have hs' : 0 < s.re := hs
    have hslit : 1 + s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.add_re, Complex.one_re]
      linarith))
    exact ((Complex.hasDerivAt_log hslit).comp_const_add 1 s).hasDerivWithinAt
  have hb (s : ℂ) (hs : s ∈ D) : ‖(1 + s)⁻¹‖ ≤ 1 := by
    have hs' : 0 < s.re := hs
    have hn : 1 ≤ ‖(1 : ℂ) + s‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.one_re]
      linarith
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hn
  have hLip : ‖f w - f z‖ ≤ ‖w - z‖ := by
    simpa only [one_mul] using hD.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
      (show z ∈ D from hz) (show w ∈ D from hw)
  let v : ℂ := (a : ℂ) * (f w - f z)
  have hsub : ‖w - z‖ ≤ ‖w - z - v‖ + ‖v‖ := by
    simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using norm_sub_le (w - z - v) (-v)
  have hmul : ‖(a : ℂ) * (f w - f z)‖ ≤ a * ‖w - z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hLip ha
  change (1 - a) * ‖w - z‖ ≤ ‖(w - (a : ℂ) * f w) - (z - (a : ℂ) * f z)‖
  have heq : w - z - (a : ℂ) * (f w - f z) =
      (w - (a : ℂ) * f w) - (z - (a : ℂ) * f z) := by ring
  dsimp only [v] at hsub
  rw [heq] at hsub
  nlinarith only [hsub, hmul]

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

/-- The rate-one Gamma density on the positive half-line. -/
def density (a u v : ℝ) : ℝ :=
  (Real.Gamma (a * u))⁻¹ * v ^ (a * u - 1) * Real.exp (-v)

private theorem density_integrable {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (density a u) (Ioi 0) := by
  have h := (gamma_absolute (mul_pos ha hu) zero_lt_one).mono_set Ioi_subset_Ici_self
  change Integrable (fun v : ℝ => (Real.Gamma (a * u))⁻¹ * v ^ (a * u - 1) *
    Real.exp (-v)) (volume.restrict (Ioi 0))
  simpa only [neg_mul, one_mul, mul_assoc] using
    h.const_mul (Real.Gamma (a * u))⁻¹

private theorem density_nonnegative {a u v : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ density a u v := by
  have hv' : 0 < v := hv
  unfold density
  positivity

/-- Absolute summability of the coefficients permits Gamma averaging term by term
for a countable spectrum in the open critical strip. -/
theorem gamma_average_mode_series {ι : Type*} [Countable ι] {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (ρ c : ι → ℂ)
    (hstrip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re ≤ 1)
    (hc : Summable (fun i => ‖c i‖)) :
    (∫ v : ℝ in Ioi 0, (density a u v : ℂ) *
        ∑' i, c i * Complex.exp (ρ i * ((u : ℂ) - v))) =
      ∑' i, c i * Complex.exp ((ρ i - (a : ℂ) * Complex.log (1 + ρ i)) * u) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (i : ι) (v : ℝ) : ℂ :=
    c i * ((density a u v : ℂ) * Complex.exp (ρ i * ((u : ℂ) - v)))
  have hDensity : Integrable (density a u) μ := density_integrable ha hu
  have hb (i : ι) : ∀ᵐ v : ℝ ∂μ, ‖F i v‖ ≤ (‖c i‖ * Real.exp u) * density a u v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hv' : 0 ≤ v := (show 0 < v from hv).le
    have he₀ : (ρ i).re * u ≤ u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hstrip i).2 hu.le
    have he₁ : (ρ i).re * v ≥ 0 := mul_nonneg (hstrip i).1.le hv'
    have he : (ρ i).re * (u - v) ≤ u := by nlinarith only [he₀, he₁]
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_nonnegative ha hu hv), Complex.norm_exp, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self,
      mul_zero, sub_zero]
    calc
      _ ≤ ‖c i‖ * (density a u v * Real.exp u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
            (density_nonnegative ha hu hv)) (norm_nonneg _)
      _ = _ := by ring
  have hboundIntegrable (i : ι) :
      Integrable (fun v : ℝ => (‖c i‖ * Real.exp u) * density a u v) μ :=
    hDensity.const_mul _
  have hF (i : ι) : Integrable (F i) μ := by
    apply (hboundIntegrable i).mono'
    · have hmeas : Measurable (F i) := by simp only [F, density]; fun_prop
      exact hmeas.aestronglyMeasurable
    · exact hb i
  have hIntegral (i : ι) :
      (∫ v : ℝ, ‖F i v‖ ∂μ) ≤ ‖c i‖ * (Real.exp u * ∫ v, density a u v ∂μ) := by
    calc
      _ ≤ ∫ v, (‖c i‖ * Real.exp u) * density a u v ∂μ :=
        integral_mono_ae (hF i).norm (hboundIntegrable i) (hb i)
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have hSum : Summable (fun i => ∫ v : ℝ, ‖F i v‖ ∂μ) :=
    (hc.mul_right _).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hIntegral
  have hPointwise (v : ℝ) : (density a u v : ℂ) *
      (∑' i, c i * Complex.exp (ρ i * ((u : ℂ) - v))) = ∑' i, F i v := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [F]
    ring
  simp_rw [hPointwise]
  rw [← integral_tsum_of_summable_integral_norm hF hSum]
  apply tsum_congr
  intro i
  dsimp only [F, μ]
  rw [integral_const_mul]
  congr 1
  exact gamma_average_mode hu ha (hstrip i).1

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualData actualZero
  actualOccurrenceEquiv firstLiMass)

private theorem density_mass {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∫ v : ℝ in Ioi 0, density a u v) = 1 := by
  simp only [density, mul_assoc]
  rw [integral_const_mul]
  rw [show (fun v : ℝ => v ^ (a * u - 1) * Real.exp (-v)) =
      (fun v : ℝ => v ^ (a * u - 1) * Real.exp (-(1 * v))) by
    funext v
    rw [one_mul]]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (mul_pos ha hu) zero_lt_one]
  simp [(Real.Gamma_pos_of_pos (mul_pos ha hu)).ne']

private def rampErrorBound : ℝ :=
  |Real.log (2 * Real.pi)| + |1 - Real.log 2| +
    (1 + |1 + Real.eulerMascheroniConstant| + |(101 / 100 : ℝ) * firstLiMass|)

private theorem ramp_error_bound (y : ℝ) :
    ‖(U (Real.exp y) : ℂ) - actualH y‖ ≤ rampErrorBound := by
  by_cases hy : 0 < y
  · rw [actual_integrated_explicit_formula hy, ← Complex.ofReal_sub]
    rw [show U (Real.exp y) - (U (Real.exp y) - Real.log (2 * Real.pi) + trivialT y) =
      Real.log (2 * Real.pi) - trivialT y by ring, Complex.norm_real, Real.norm_eq_abs]
    have hT : |trivialT y| ≤ |1 - Real.log 2| :=
      (abs_of_nonneg (trivialT_nonneg hy.le)).le.trans
        ((trivialT_le_mass hy.le).trans (le_abs_self _))
    unfold rampErrorBound
    linarith [abs_sub (Real.log (2 * Real.pi)) (trivialT y),
      abs_nonneg (1 + Real.eulerMascheroniConstant),
      abs_nonneg ((101 / 100 : ℝ) * firstLiMass)]
  · have hy' : y ≤ 0 := le_of_not_gt hy
    have hexp : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy'
    have hpart : mangoldtPart (Real.exp y) = 0 := by
      unfold mangoldtPart
      have hz (n : ℕ) : mangoldtRamp n (Real.exp y) = 0 := by
        rcases n with _ | n
        · simp [mangoldtRamp]
        rcases n with _ | n
        · simp [mangoldtRamp]
        apply ramp_zero_of_lt (Real.exp_pos _).le
        exact hexp.trans_lt (by exact_mod_cast (show 1 < n + 1 + 1 by omega))
      simp only [hz, tsum_zero]
    have hlog : -(Real.exp y * y) ≤ 1 := by
      have h₁ : -y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg y)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
      linarith only [h₂]
    have hU : |U (Real.exp y)| ≤ 1 + |1 + Real.eulerMascheroniConstant| := by
      rw [U_eq_complete_ramps (Real.exp_pos _).le, hpart, Real.log_exp, zero_sub]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_nonneg _) hy')), abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact add_le_add hlog
        (mul_le_of_le_one_right (abs_nonneg _) hexp)
    have hH : ‖actualH y‖ ≤ |(101 / 100 : ℝ) * firstLiMass| := by
      simpa only [max_eq_right hy', Real.exp_zero, mul_one] using
        (actualH_bound y).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _))
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold rampErrorBound
    linarith [abs_nonneg (Real.log (2 * Real.pi)), abs_nonneg (1 - Real.log 2)]

/-- The actual Robin ramp averaged against the causal rate-one Gamma kernel. -/
def gammaRampAverage (a u : ℝ) : ℂ :=
  ∫ v : ℝ in Ioi 0, (density a u v : ℂ) * (U (Real.exp (u - v)) : ℂ)

/-- The Gamma average of the actual Robin ramp has the transformed complete
nontrivial-zero spectrum, with a remainder bounded uniformly in scale and shape. -/
theorem gamma_ramp_actual_expansion :
    ∃ C : ℝ, ∀ {a u : ℝ}, 0 < a → 0 < u →
      ‖gammaRampAverage a u -
        ∑' k : ℕ, actualCoeff k * Complex.exp
          ((actualZero k - (a : ℂ) * Complex.log (1 + actualZero k)) * u)‖ ≤ C := by
  refine ⟨rampErrorBound, ?_⟩
  intro a u ha hu
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (v : ℝ) : ℂ := (density a u v : ℂ) * (U (Real.exp (u - v)) : ℂ)
  let H (v : ℝ) : ℂ := (density a u v : ℂ) * actualH (u - v)
  have hdensity : Measurable (fun v : ℝ => (density a u v : ℂ)) := by
    unfold density
    fun_prop
  have hFmeas : Measurable F := by
    have hU : Continuous (fun v : ℝ => U (Real.exp (u - v))) :=
      U_exp_continuous.comp (continuous_const.sub continuous_id)
    exact hdensity.mul (Complex.continuous_ofReal.measurable.comp hU.measurable)
  have hHmeas : Measurable H := by
    have hHcont : Continuous (fun v : ℝ => actualH (u - v)) :=
      actualH_continuous.comp (continuous_const.sub continuous_id)
    exact hdensity.mul hHcont.measurable
  have habs : ∀ᵐ v : ℝ ∂μ, ‖F v - H v‖ ≤ rampErrorBound * density a u v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    dsimp only [F, H]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_nonnegative ha hu hv), mul_comm rampErrorBound]
    exact mul_le_mul_of_nonneg_left (ramp_error_bound (u - v))
      (density_nonnegative ha hu hv)
  have hDensity : Integrable (density a u) μ := density_integrable ha hu
  have hE : Integrable (F - H) μ :=
    (hDensity.const_mul rampErrorBound).mono'
      (hFmeas.sub hHmeas).aestronglyMeasurable habs
  have hbound : ∀ᵐ v : ℝ ∂μ,
      ‖H v‖ ≤ ((101 / 100 : ℝ) * firstLiMass * Real.exp u) * density a u v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have h₀ : 0 ≤ (101 / 100 : ℝ) * firstLiMass := by
      exact mul_nonneg (by norm_num)
        D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds.firstLiMass_pos.le
    have hv' : 0 < v := hv
    have hm : max (u - v) 0 ≤ u := max_le (by linarith) hu.le
    dsimp only [H]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_nonnegative ha hu hv), mul_comm _ (density a u v)]
    exact mul_le_mul_of_nonneg_left
      ((actualH_bound (u - v)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) h₀))
      (density_nonnegative ha hu hv)
  have hH : Integrable H μ := (hDensity.const_mul _).mono' hHmeas.aestronglyMeasurable hbound
  have hF : Integrable F μ := by
    convert hE.add hH using 1
    ext v
    exact (sub_add_cancel (F v) (H v)).symm
  have hSpectrum :
      (∫ v : ℝ, H v ∂μ) =
        ∑' k : ℕ, actualCoeff k * Complex.exp
          ((actualZero k - (a : ℂ) * Complex.log (1 + actualZero k)) * u) := by
    have hstrip (k : ℕ) : 0 < (actualZero k).re ∧ (actualZero k).re ≤ 1 := by
      obtain ⟨hpos, hlt⟩ := (actualData.zero_isNontrivial
        (actualOccurrenceEquiv k).1).2
      exact ⟨hpos, hlt.le⟩
    simpa only [H, μ, actualH, Complex.ofReal_sub, mul_comm _ (actualZero _)] using
      gamma_average_mode_series ha hu actualZero actualCoeff hstrip
        actualCoeff_hasSum.summable.norm
  rw [← hSpectrum]
  change ‖(∫ v : ℝ, F v ∂μ) - ∫ v : ℝ, H v ∂μ‖ ≤ rampErrorBound
  rw [← integral_sub hF hH]
  calc
    _ ≤ ∫ v : ℝ, ‖F v - H v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, rampErrorBound * density a u v ∂μ :=
      integral_mono_ae hE.norm (hDensity.const_mul _) habs
    _ = _ := by
      rw [integral_const_mul]
      change rampErrorBound * (∫ v : ℝ in Ioi 0, density a u v) = _
      rw [density_mass ha hu, mul_one]

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open Zeta23 (IsNontrivialZero zetaZeroConfig)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualData actual_height_gt_fourteen)
open scoped ComplexConjugate

/-- Effective exponent after the scale-dependent Gamma transfer. -/
def effectiveExponent (a : ℝ) (z : ℂ) : ℂ :=
  z - (a : ℂ) * Complex.log (1 + z)

theorem effectiveExponent_re (a : ℝ) (z : ℂ) :
    (effectiveExponent a z).re = z.re - a * Real.log ‖1 + z‖ := by
  simp only [effectiveExponent, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]

theorem effectiveExponent_im (a : ℝ) (z : ℂ) :
    (effectiveExponent a z).im = z.im - a * Complex.arg (1 + z) := by
  simp only [effectiveExponent, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]

private theorem norm_one_add_gt_one {z : ℂ} (hz : 0 < z.re) :
    1 < ‖1 + z‖ := by
  have h := Complex.re_le_norm (1 + z)
  simp only [Complex.add_re, Complex.one_re] at h
  linarith

private theorem nontrivialZero_conj {z : ℂ} (hz : IsNontrivialZero z) :
    IsNontrivialZero (conj z) := by
  have hz1 : z ≠ 1 := by
    intro eq
    have hlt := hz.2.2
    rw [eq, Complex.one_re] at hlt
    exact (lt_irrefl _) hlt
  refine ⟨?_, by simpa using hz.2.1, by simpa using hz.2.2⟩
  rw [Zeta23.riemannZeta_conj hz1, hz.1, map_zero]

private theorem exists_positive_ordinate : ∃ z, IsNontrivialZero z ∧ 0 < z.im := by
  let z := actualData.zero 0
  have hz : D5.S3.Weil.ZeroSum.IsNontrivialZero z := actualData.zero_isNontrivial 0
  have hheight := actual_height_gt_fourteen z hz
  have hne : z.im ≠ 0 := by
    intro he
    norm_num [he] at hheight
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact ⟨conj z, nontrivialZero_conj hz, by simpa using neg_pos.mpr hneg⟩
  · exact ⟨z, hz, hpos⟩

/-- One finite set contains every positive-ordinate maximizer for every
parameter in a fixed compact interval away from zero. -/
theorem finite_positive_ordinate_candidates {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    ∃ s : Finset ℂ, s.Nonempty ∧
      (∀ z ∈ s, IsNontrivialZero z ∧ 0 < z.im) ∧
      (∀ {a : ℝ}, l ≤ a → a ≤ h → ∃ z₀ ∈ s,
        ∀ z, IsNontrivialZero z → 0 < z.im →
          (effectiveExponent a z₀).re ≤ (effectiveExponent a z).re → z ∈ s) := by
  classical
  obtain ⟨z₀, hz₀, hpos₀⟩ := exists_positive_ordinate
  let B := z₀.re - h * Real.log ‖1 + z₀‖
  let T := Real.exp ((1 - B) / l)
  have hbase {a : ℝ} (hah : a ≤ h) : B ≤ (effectiveExponent a z₀).re := by
    rw [effectiveExponent_re]
    dsimp only [B]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hah
      (Real.log_nonneg (norm_one_add_gt_one hz₀.2.1).le)) _
  have hcut {a : ℝ} (ha : l ≤ a) {z : ℂ} (hz : IsNontrivialZero z)
      (hB : B ≤ (effectiveExponent a z).re) : z.im ≤ T := by
    have hn := norm_one_add_gt_one hz.2.1
    have hlog : 0 ≤ Real.log ‖1 + z‖ := Real.log_nonneg hn.le
    rw [effectiveExponent_re] at hB
    have hle : Real.log ‖1 + z‖ ≤ (1 - B) / l := by
      apply (le_div_iff₀' hl).mpr
      linarith [mul_le_mul_of_nonneg_right ha hlog, hz.2.2]
    have hnorm := (Real.log_le_iff_le_exp (zero_lt_one.trans hn)).mp hle
    have him : z.im ≤ ‖1 + z‖ := by
      simpa only [Complex.add_im, Complex.one_im, zero_add] using Complex.im_le_norm (1 + z)
    exact him.trans hnorm
  let S := zetaZeroConfig.carrier ∩ {z : ℂ | 0 < z.im ∧ z.im ≤ T}
  have hS : S.Finite := zetaZeroConfig.finite_window 0 T
  let s := hS.toFinset
  have hmem (z : ℂ) :
      z ∈ s ↔ IsNontrivialZero z ∧ 0 < z.im ∧ z.im ≤ T := by
    rw [Set.Finite.mem_toFinset]
    change (z ∈ zetaZeroConfig.carrier ∧ 0 < z.im ∧ z.im ≤ T) ↔ _
    rw [Zeta23.zetaZeroConfig_carrier]
    rfl
  have hm₀ : z₀ ∈ s := (hmem z₀).mpr ⟨hz₀, hpos₀, hcut le_rfl hz₀ (hbase hlh)⟩
  refine ⟨s, ⟨z₀, hm₀⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨((hmem z).mp hz).1, ((hmem z).mp hz).2.1⟩
  · intro a ha hah
    exact ⟨z₀, hm₀, fun z hz hp hb => (hmem z).mpr ⟨hz, hp, hcut ha hz ((hbase hah).trans hb)⟩⟩

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open D5.S3.Weil.Mertens.IntegratedExplicit (actualCoeff actualCoeff_hasSum)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
  (actualData actualZero actualOccurrenceEquiv ActualZeroOccurrence actual_height_gt_fourteen)
open MaximalRealPartProjection (maximalSeries tendsto_exp_mul_tsum_sub_maximalSeries)
open Zeta23 (IsNontrivialZero)
open scoped BigOperators ComplexConjugate Topology

private theorem effectiveExponent_conj (a : ℝ) {z : ℂ} (hz : 0 < z.re) :
    effectiveExponent a (conj z) = conj (effectiveExponent a z) := by
  have hpos : 0 ≤ (1 + z).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have harg : (1 + z).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inl hpos)).ne
  simp only [effectiveExponent, map_sub, map_mul, map_one, Complex.conj_ofReal,
    ← Complex.log_conj _ harg, map_add]

private theorem gamma_occurrence_pair_hasSum {n j : ℕ} (hnj : n ≠ j) (f : ℂ → ℂ) :
    HasSum (fun k : ℕ =>
      if actualZero k = actualData.zero n ∨ actualZero k = actualData.zero j then
        f (actualZero k) else 0)
      ((actualData.multiplicity n : ℂ) * f (actualData.zero n) +
        (actualData.multiplicity j : ℂ) * f (actualData.zero j)) := by
  classical
  let s : Finset ActualZeroOccurrence :=
    ({n, j} : Finset ℕ).sigma (fun i => (Finset.univ : Finset (Fin (actualData.multiplicity i))))
  let g : ActualZeroOccurrence → ℂ := fun p =>
    if actualData.zero p.1 = actualData.zero n ∨ actualData.zero p.1 = actualData.zero j then
      f (actualData.zero p.1) else 0
  have hg : HasSum g (∑ p ∈ s, g p) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    simp only [s, Finset.mem_sigma, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true, not_or] at hp
    refine if_neg ?_
    rintro (hn | hj)
    · exact hp.1 (actualData.zero_injective hn)
    · exact hp.2 (actualData.zero_injective hj)
  have hsum : (∑ p ∈ s, g p) =
      (actualData.multiplicity n : ℂ) * f (actualData.zero n) +
        (actualData.multiplicity j : ℂ) * f (actualData.zero j) := by
    dsimp only [s]
    rw [Finset.sum_sigma, Finset.sum_pair hnj]
    simp only [g, eq_self, true_or, or_true, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hg
  apply ((actualOccurrenceEquiv.hasSum_iff).2 hg).congr_fun
  intro k
  simp only [Function.comp_apply, g, actualZero]
  exact congrArg
    (fun d : Decidable (actualZero k = actualData.zero n ∨ actualZero k = actualData.zero j) =>
      @ite ℂ _ d (f (actualZero k)) 0)
    (Subsingleton.elim _ _)

/-- A unique positive-ordinate Gamma leader gives a single nonzero conjugate
pair in the normalized actual Robin ramp, with a remainder tending to zero. -/
theorem gamma_ramp_tendsto_leading_pair {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : IsNontrivialZero z) (hzpos : 0 < z.im)
    (hmax : ∀ w, IsNontrivialZero w → 0 < w.im → w ≠ z →
      (effectiveExponent a w).re < (effectiveExponent a z).re)
    (hA : 0 < (effectiveExponent a z).re) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun t : ℝ =>
        Real.exp (- (effectiveExponent a z).re * t) * (gammaRampAverage a t).re -
          2 * (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re)
        atTop (𝓝 0) := by
  classical
  let A := (effectiveExponent a z).re
  let w (k : ℕ) := effectiveExponent a (actualZero k)
  have hpair (u : ℂ) (hu : IsNontrivialZero u) :
      (effectiveExponent a u).re ≤ A ∧
        ((effectiveExponent a u).re = A ↔ u = z ∨ u = conj z) := by
    have hconj : (effectiveExponent a (conj z)).re = A := by
      rw [effectiveExponent_conj a hz.2.1, Complex.conj_re]
    by_cases hp : u = z ∨ u = conj z
    · have he : (effectiveExponent a u).re = A := hp.elim
        (fun he => by rw [he]) (fun he => he ▸ hconj)
      exact ⟨he.le, ⟨fun _ => hp, fun _ => he⟩⟩
    · have hheight := actual_height_gt_fourteen u
        (show D5.S3.Weil.ZeroSum.IsNontrivialZero u from hu)
      have him : u.im ≠ 0 := by
        intro he
        norm_num [he] at hheight
      have hlt : (effectiveExponent a u).re < A := by
        rcases lt_or_gt_of_ne him with hneg | hpos
        · have hn : conj u ≠ z := by
            intro he
            apply hp
            exact Or.inr (by simpa only [Complex.conj_conj] using congrArg conj he)
          have hl := hmax (conj u) (nontrivialZero_conj hu) (by
            simpa only [Complex.conj_im] using neg_pos.mpr hneg) hn
          simpa only [effectiveExponent_conj a hu.2.1, Complex.conj_re] using hl
        · exact hmax u hu hpos (fun he => hp (Or.inl he))
      exact ⟨hlt.le, ⟨fun he => (hlt.ne he).elim, fun he => (hp he).elim⟩⟩
  have hzero (k : ℕ) : IsNontrivialZero (actualZero k) :=
    actualData.zero_isNontrivial (actualOccurrenceEquiv k).1
  have hwmax (k : ℕ) : (w k).re ≤ A := (hpair _ (hzero k)).1
  obtain ⟨n, hn⟩ := actualData.zero_exhaustive
    (show D5.S3.Weil.ZeroSum.IsNontrivialZero z from hz)
  let m := actualData.multiplicity n
  have hj : actualData.zero (actualData.conjugation n) = conj z := by
    rw [actualData.zero_conjugation, hn]
  have hnj : n ≠ actualData.conjugation n := by
    intro he
    rw [← he, hn] at hj
    have him := congrArg Complex.im hj
    simp only [Complex.conj_im] at him
    linarith only [him, hzpos]
  let c : ℂ := (m : ℂ) * (1 / (z * (1 - z)))
  have hzne : z ≠ 0 := fun he => hzpos.ne' (by simpa only [he, Complex.zero_im])
  have hzone : z ≠ 1 := fun he => hzpos.ne' (by simpa only [he, Complex.one_im])
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast (actualData.multiplicity_pos n).ne')
    (one_div_ne_zero (mul_ne_zero hzne (sub_ne_zero.mpr hzone.symm)))
  have hleading (t : ℝ) : maximalSeries actualCoeff w A t =
      ((2 * (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    let f (u : ℂ) := (1 / (u * (1 - u))) *
      Complex.exp ((t : ℂ) * (effectiveExponent a u - (A : ℂ)))
    have hf : f (conj z) = conj (f z) := by
      simp only [f, effectiveExponent_conj a hz.2.1, map_div₀, map_one, map_mul, map_sub,
        Complex.conj_ofReal, ← Complex.exp_conj]
    have hs := gamma_occurrence_pair_hasSum hnj f
    rw [hn, hj, actualData.multiplicity_conjugation, hf, ← mul_add] at hs
    calc
      _ = (m : ℂ) * (f z + conj (f z)) := by
        rw [← hs.tsum_eq]
        unfold maximalSeries
        apply tsum_congr
        intro k
        change (if (w k).re = A then actualCoeff k *
          Complex.exp ((t : ℂ) * (w k - (A : ℂ))) else 0) = _
        have hiff : (w k).re = A ↔ actualZero k = z ∨ actualZero k = conj z :=
          (hpair _ (hzero k)).2
        by_cases hp : actualZero k = z ∨ actualZero k = conj z
        · simp only [if_pos (hiff.mpr hp), if_pos hp] <;> rfl
        · simp only [if_neg (fun he => hp (hiff.mp he)), if_neg hp]
      _ = _ := by
        rw [Complex.add_conj]
        have he : effectiveExponent a z - (A : ℂ) = ((effectiveExponent a z).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [A]
        have hcRe : (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re =
            (m : ℝ) * (f z).re := by
          rw [show (t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I =
            (t : ℂ) * (effectiveExponent a z - (A : ℂ)) by rw [he]; ring]
          simp only [c, f, mul_assoc, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, zero_mul, sub_zero]
        rw [hcRe]
        push_cast
        ring
  have hlim := (Complex.continuous_re.tendsto (0 : ℂ)).comp
    (tendsto_exp_mul_tsum_sub_maximalSeries actualCoeff_hasSum.summable.norm hwmax)
  have hproj : Tendsto (fun t : ℝ =>
      Real.exp (-A * t) * (∑' k, actualCoeff k * Complex.exp (w k * (t : ℂ))).re -
        2 * (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, hleading, Complex.zero_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm _ (w _)] using hlim
  obtain ⟨C, hC⟩ := gamma_ramp_actual_expansion
  have hp : Tendsto (fun t : ℝ => Real.exp (-A * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hA))
  have herr : Tendsto (fun t : ℝ =>
      Real.exp (-A * t) *
        ((gammaRampAverage a t).re -
          (∑' k, actualCoeff k * Complex.exp (w k * (t : ℂ))).re)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [zero_mul] using hp.mul_const C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Complex.sub_re]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (hC ha ht)) (Real.exp_nonneg _)
  refine ⟨c, hc, ?_⟩
  have hadd := herr.add hproj
  simp only [add_zero] at hadd
  convert hadd using 1
  funext t
  ring

end ScaleGammaSpectralDraft

set_option autoImplicit false

open Finset

namespace DyadicSingleFrequencyDraft

private theorem norm_geometric_block {z c : ℂ} (hz : ‖z‖ = 1) (hc : ‖c‖ = 1)
    (hz₁ : z ≠ 1) (N : ℕ) :
    ‖∑ j ∈ range N, c * z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [← mul_sum, norm_mul, hc, one_mul, geom_sum_eq hz₁, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by simp [norm_pow, hz, one_pow]; norm_num

private theorem re_geometric_block {z c : ℂ} (hz : ‖z‖ = 1) (hc : ‖c‖ = 1)
    (hz₁ : z ≠ 1) (N : ℕ) :
    |∑ j ∈ range N, (c * z ^ j).re| ≤ 2 / ‖z - 1‖ := by
  have hsum := map_sum Complex.reCLM (fun j : ℕ => c * z ^ j) (range N)
  change (∑ j ∈ range N, c * z ^ j).re =
    ∑ j ∈ range N, (c * z ^ j).re at hsum
  rw [← hsum]
  exact (Complex.abs_re_le_norm _).trans (norm_geometric_block hz hc hz₁ N)

private theorem re_square_formula (z : ℂ) (hz : ‖z‖ = 1) :
    2 * z.re ^ 2 = 1 + (z ^ 2).re := by
  have hn := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz] at hn
  have hs : (z ^ 2).re = z.re * z.re - z.im * z.im := by
    rw [pow_two, Complex.mul_re]
  rw [hs]
  nlinarith only [hn]

/-- One block length works for every initial unit phase and both signs. -/
theorem exists_uniform_two_sign_block {z : ℂ} (hz : ‖z‖ = 1) (hnr : z ^ 2 ≠ 1) :
    ∃ N : ℕ, ∀ c : ℂ, ‖c‖ = 1 →
      (∃ j < N, (1 / 8 : ℝ) < (c * z ^ j).re) ∧
      (∃ j < N, (c * z ^ j).re < -(1 / 8 : ℝ)) := by
  have hz₁ : z ≠ 1 := by
    intro he
    exact hnr (by simp [he])
  let C₁ : ℝ := 2 / ‖z - 1‖
  let C₂ : ℝ := 2 / ‖z ^ 2 - 1‖
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C₁ + 2 * C₂)
  have hpos (c : ℂ) (hc : ‖c‖ = 1) : ∃ j < N, (1 / 8 : ℝ) < (c * z ^ j).re := by
    by_contra! hnone
    let x (j : ℕ) := (c * z ^ j).re
    let y (j : ℕ) := (c ^ 2 * (z ^ 2) ^ j).re
    have hm₁ : |∑ j ∈ range N, x j| ≤ C₁ := re_geometric_block hz hc hz₁ N
    have hm₂ : |∑ j ∈ range N, y j| ≤ C₂ := by
      apply re_geometric_block _ _ hnr N
      · simp [norm_pow, hz]
      · simp [norm_pow, hc]
    have hp (j : ℕ) (hj : j ∈ range N) : 1 + y j ≤ (1 / 2 : ℝ) - 2 * x j := by
      have hnorm : ‖c * z ^ j‖ = 1 := by simp [norm_pow, hc, hz]
      have hx : |x j| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hnorm
      have hsq : (x j) ^ 2 ≤ |x j| := by
        rw [← sq_abs (x j)]
        nlinarith only [hx, abs_nonneg (x j),
          mul_nonneg (abs_nonneg (x j)) (sub_nonneg.mpr hx)]
      have hlinear : |x j| ≤ (1 / 4 : ℝ) - x j := by
        apply abs_le.mpr
        exact ⟨by linarith, by linarith [hnone j (mem_range.mp hj)]⟩
      have hid : 2 * (x j) ^ 2 = 1 + y j := by
        have hpowers : (z ^ j) ^ 2 = (z ^ 2) ^ j := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
        have h := re_square_formula (c * z ^ j) hnorm
        simpa only [x, y, mul_pow, hpowers] using h
      linarith
    have hsum := sum_le_sum hp
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum,
      card_range, nsmul_eq_mul, mul_one] at hsum
    have hlow₁ := (abs_le.mp hm₁).1
    have hlow₂ := (abs_le.mp hm₂).1
    linarith only [hN, hsum, hlow₁, hlow₂]
  refine ⟨N, fun c hc => ⟨hpos c hc, ?_⟩⟩
  obtain ⟨j, hj, hre⟩ := hpos (-c) (by simpa only [norm_neg] using hc)
  refine ⟨j, hj, ?_⟩
  simp only [neg_mul, Complex.neg_re] at hre
  linarith only [hre]

end DyadicSingleFrequencyDraft

set_option autoImplicit false

namespace DyadicSquareBlockDraft

/-- A fixed dyadic valuation is assigned throughout each whole square block. -/
def parameterIndex (j : ℕ) : ℕ := (Nat.sqrt j + 1).factorization 2

/-- Each sufficiently late proportional window on the logarithmic lattice
contains an arbitrarily long complete block for any one fixed parameter. -/
theorem eventually_contains_square_block (k N : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ m : ℕ, J ≤ m ^ 2 ∧
      (((m + 1) ^ 2 : ℕ) : ℝ) ≤ b * (J : ℝ) ∧ N ≤ 2 * m + 1 ∧
      ∀ j : ℕ, m ^ 2 ≤ j → j < (m + 1) ^ 2 → parameterIndex j = k := by
  let p : ℕ := 2 ^ k
  have hp : 0 < p := by positivity
  let C : ℕ := 3 * p + 1
  let δ : ℝ := Real.sqrt b - 1
  have hsqrt : 1 < Real.sqrt b := Real.lt_sqrt_of_sq_lt (by simpa using hb)
  have hδ : 0 < δ := sub_pos.mpr hsqrt
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) / δ)
  let Q := max K N
  refine ⟨Q ^ 2, ?_⟩
  intro J hJ
  let t := Nat.sqrt J
  have hQ : Q ≤ t := Nat.le_sqrt.mpr (by simpa only [pow_two] using hJ)
  let a := (t + 1) / (2 * p)
  let r := 2 * a + 3
  let m := p * r - 1
  have hr : 0 < r := by dsimp [r]; omega
  have hmSucc : m + 1 = p * r := Nat.sub_add_cancel (Nat.succ_le_of_lt (mul_pos hp hr))
  have hrExpr : p * r = 2 * p * a + 3 * p := by dsimp only [r]; ring
  have hquot : 2 * p * a ≤ t + 1 := by
    simpa only [a, Nat.mul_comm (2 * p)] using Nat.div_mul_le_self (t + 1) (2 * p)
  have hquotHi : t + 1 < 2 * p * a + 2 * p := by
    have hrest := Nat.mod_lt (t + 1) (by positivity : 0 < 2 * p)
    have he := Nat.mod_add_div (t + 1) (2 * p)
    change (t + 1) % (2 * p) + 2 * p * a = t + 1 at he
    omega
  have htm : t + 1 ≤ m := by
    apply Nat.lt_succ_iff.mp
    change t + 1 < m + 1
    rw [hmSucc, hrExpr]
    omega
  have hmC : m + 1 ≤ t + C := by rw [hmSucc, hrExpr]; dsimp only [C]; omega
  have hJm : J ≤ m ^ 2 :=
    (Nat.lt_succ_sqrt' J).le.trans (Nat.pow_le_pow_left htm 2)
  have hNt : N ≤ t := (le_max_right K N).trans hQ
  have hKm : K ≤ t := (le_max_left K N).trans hQ
  have hC : (C : ℝ) ≤ δ * (t : ℝ) := by
    have htK : (K : ℝ) ≤ (t : ℝ) := by exact_mod_cast hKm
    have hcore : (C : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    rw [mul_comm]
    exact hcore.le.trans (mul_le_mul_of_nonneg_right htK hδ.le)
  have hbound : ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt b * (t : ℝ) := by
    have h := (show ((m + 1 : ℕ) : ℝ) ≤ (t : ℝ) + (C : ℝ) by exact_mod_cast hmC)
    dsimp [δ] at hC
    linarith only [h, hC]
  have hsq : (((m + 1) ^ 2 : ℕ) : ℝ) ≤ b * (J : ℝ) := by
    push_cast
    calc
      _ ≤ (Real.sqrt b * (t : ℝ)) ^ 2 := by
        exact (sq_le_sq₀ (by positivity) (by positivity)).2 (by simpa using hbound)
      _ = b * (t : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ b)]
      _ ≤ b * (J : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ b)
        exact_mod_cast Nat.sqrt_le' J
  refine ⟨m, hJm, hsq, by omega, ?_⟩
  intro j hj hj'
  have hlow : m ≤ Nat.sqrt j := Nat.le_sqrt.mpr (by simpa only [pow_two] using hj)
  have hhigh : Nat.sqrt j < m + 1 := Nat.sqrt_lt.mpr (by simpa only [pow_two] using hj')
  have hroot : Nat.sqrt j = m := by omega
  have hnodvd : ¬ 2 ∣ r := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp only [r]
    omega
  have hrFac : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnodvd
  rw [parameterIndex, hroot, hmSucc, Nat.factorization_mul hp.ne' hr.ne',
    Finsupp.add_apply, hrFac, add_zero]
  simp [p, Nat.prime_two.factorization_pow]

end DyadicSquareBlockDraft
namespace ScaleGammaSpectralDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit
open scoped BigOperators

/-- The causal truncated Gamma average of the actual ramp has a fixed finite
arithmetical prefix. Each term uses the same lower cutoff and Gamma density. -/
theorem gamma_ramp_finite_prefix {a u v₀ : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hv₀ : 0 ≤ v₀) :
    let N := ⌊Real.exp (u - v₀)⌋₊ + 1
    (∫ v in Ioi v₀, density a u v * U (Real.exp (u - v))) =
      (∑ n ∈ Finset.range N, ∫ v in Ioi v₀,
        density a u v * mangoldtRamp n (Real.exp (u - v))) +
      (∫ v in Ioi v₀,
        density a u v * ((1 + Real.eulerMascheroniConstant - (u - v)) *
          Real.exp (u - v))) := by
  dsimp only
  let N := ⌊Real.exp (u - v₀)⌋₊ + 1
  let μ := volume.restrict (Ioi v₀)
  let F (n : ℕ) (v : ℝ) := density a u v * mangoldtRamp n (Real.exp (u - v))
  let D (v : ℝ) := density a u v *
    ((1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v))
  have hDensity : Integrable (density a u) μ :=
    (density_integrable ha hu).mono_set (Ioi_subset_Ioi hv₀)
  have hDensityMeas : Measurable (density a u) := by
    unfold density
    fun_prop
  have hF (n : ℕ) : Integrable (F n) μ := by
    let M := mangoldtRamp n (Real.exp u)
    apply (hDensity.const_mul M).mono'
    · exact (hDensityMeas.mul ((mangoldtRamp_continuous n).comp
        (Real.continuous_exp.comp (continuous_const.sub continuous_id))).measurable).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hvpos : v ∈ Ioi (0 : ℝ) := hv₀.trans_lt (show v₀ < v from hv)
      have hd := density_nonnegative ha hu hvpos
      have hmono : mangoldtRamp n (Real.exp (u - v)) ≤ M := by
        unfold M mangoldtRamp
        gcongr
        exact sub_le_self u (show 0 < v from hvpos).le
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd (mangoldtRamp_nonneg _ _)),
        mul_comm M]
      exact mul_le_mul_of_nonneg_left hmono hd
  have hD : Integrable D μ := by
    let M := (|1 + Real.eulerMascheroniConstant - u| + 1) * Real.exp u
    apply (hDensity.const_mul M).mono'
    · have hcont : Continuous (fun v : ℝ =>
          (1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v)) := by
        fun_prop
      exact (hDensityMeas.mul hcont.measurable).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hvpos : v ∈ Ioi (0 : ℝ) := hv₀.trans_lt (show v₀ < v from hv)
      have hz : 0 ≤ v := (show 0 < v from hvpos).le
      have hExp : Real.exp (u - v) ≤ Real.exp u :=
        Real.exp_le_exp.mpr (sub_le_self _ hz)
      have hProd : v * Real.exp (u - v) ≤ Real.exp u := by
        have hve : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
        calc
          _ ≤ Real.exp v * Real.exp (u - v) :=
            mul_le_mul_of_nonneg_right hve (Real.exp_nonneg _)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have hInner :
          |(1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v)| ≤ M := by
        rw [show 1 + Real.eulerMascheroniConstant - (u - v) =
          (1 + Real.eulerMascheroniConstant - u) + v by ring,
          abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        have happ := abs_add_le (1 + Real.eulerMascheroniConstant - u) v
        rw [abs_of_nonneg hz] at happ
        calc
          _ ≤ (|1 + Real.eulerMascheroniConstant - u| + v) * Real.exp (u - v) :=
            mul_le_mul_of_nonneg_right happ (Real.exp_nonneg _)
          _ ≤ M := by
            dsimp only [M]
            rw [add_mul, add_mul, one_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hExp (abs_nonneg _)) hProd
      dsimp only [D]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonnegative ha hu hvpos), mul_comm M]
      exact mul_le_mul_of_nonneg_left hInner (density_nonnegative ha hu hvpos)
  change (∫ v, density a u v * U (Real.exp (u - v)) ∂μ) =
    (∑ n ∈ Finset.range N, ∫ v, F n v ∂μ) + ∫ v, D v ∂μ
  rw [← integral_finsetSum _ (fun n _ => hF n),
    ← integral_add (integrable_finsetSum _ (fun n _ => hF n)) hD]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hvle : v₀ ≤ v := (show v₀ < v from hv).le
  have hLt : Real.exp (u - v) < (N : ℝ) := by
    refine (Real.exp_le_exp.mpr (sub_le_sub_left hvle _)).trans_lt ?_
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one _
  change density a u v * U (Real.exp (u - v)) =
    (∑ n ∈ Finset.range N, F n v) + D v
  rw [U_eq_complete_ramps (Real.exp_nonneg _), Real.log_exp,
    mangoldtPart_eq_range (Real.exp_nonneg _) hLt]
  simp only [F, D, ← Finset.mul_sum]
  ring

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open Zeta23 (IsNontrivialZero)
open scoped BigOperators

private theorem exists_rational_avoiding (s : Finset ℝ) {l h : ℝ} (hlh : l < h) :
    ∃ q : ℚ, l < (q : ℝ) ∧ (q : ℝ) < h ∧ (q : ℝ) ∉ s := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty =>
    obtain ⟨q, hql, hqh⟩ := exists_rat_btwn hlh
    exact ⟨q, hql, hqh, by simp⟩
  | @insert b s hb ih =>
    by_cases hbl : l < b
    · obtain ⟨q, hql, hqh, hqs⟩ := ih (lt_min hlh hbl)
      have hqb : (q : ℝ) < b := hqh.trans_le (min_le_right _ _)
      exact ⟨q, hql, hqh.trans_le (min_le_left _ _),
        fun hm => (Finset.mem_insert.mp hm).elim hqb.ne hqs⟩
    · obtain ⟨q, hql, hqh, hqs⟩ := ih hlh
      have hbq : b < (q : ℝ) := (le_of_not_gt hbl).trans_lt hql
      exact ⟨q, hql, hqh, fun hm => (Finset.mem_insert.mp hm).elim hbq.ne' hqs⟩

private theorem same_log_and_re_of_positive_ordinate {z w : ℂ}
    (hz : IsNontrivialZero z ∧ 0 < z.im) (hw : IsNontrivialZero w ∧ 0 < w.im)
    (hre : z.re = w.re) (hlog : Real.log ‖1 + z‖ = Real.log ‖1 + w‖) : z = w := by
  have hnorm : ‖1 + z‖ = ‖1 + w‖ := by
    apply Real.log_injOn_pos (zero_lt_one.trans (norm_one_add_gt_one hz.1.2.1))
      (zero_lt_one.trans (norm_one_add_gt_one hw.1.2.1))
    exact hlog
  have hsq := congrArg (fun t : ℝ => t ^ 2) hnorm
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im, zero_add, hre] at hsq
  apply Complex.ext hre
  apply (sq_eq_sq₀ hz.2.le hw.2.le).1
  nlinarith only [hsq]

/-- Each compact interval of positive parameters contains a rational admitting
a unique leading positive-ordinate zero and no alias at that frequency on
the exact dyadic lattice. -/
theorem exists_rational_unique_dyadic_leader {l h : ℝ} (hl : 0 < l) (hlh : l < h) :
    ∃ (q : ℚ) (z : ℂ), l < (q : ℝ) ∧ (q : ℝ) < h ∧
      IsNontrivialZero z ∧ 0 < z.im ∧
      (∀ w, IsNontrivialZero w → 0 < w.im → w ≠ z →
        (effectiveExponent (q : ℝ) w).re < (effectiveExponent (q : ℝ) z).re) ∧
      (∀ m : ℤ, (effectiveExponent (q : ℝ) z).im * Real.log 2 ≠ (m : ℝ) * Real.pi) := by
  classical
  obtain ⟨s, hs, hzS, hwindow⟩ := finite_positive_ordinate_candidates hl hlh.le
  let logN (z : ℂ) := Real.log ‖1 + z‖
  let ties := (s ×ˢ s).image (fun p : ℂ × ℂ => (p.1.re - p.2.re) / (logN p.1 - logN p.2))
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let T := ∑ z ∈ s, |z.im|
  let M : ℤ := ⌈(T + h * Real.pi) * L / Real.pi⌉
  let aliases := (s ×ˢ Finset.Icc (-M) M).image
    (fun p : ℂ × ℤ => (p.1.im * L - (p.2 : ℝ) * Real.pi) / (Complex.arg (1 + p.1) * L))
  obtain ⟨q, hql, hqh, hqa⟩ := exists_rational_avoiding (ties ∪ aliases) hlh
  have htie : (q : ℝ) ∉ ties := fun hq => hqa (Finset.mem_union.mpr (Or.inl hq))
  have halias : (q : ℝ) ∉ aliases := fun hq => hqa (Finset.mem_union.mpr (Or.inr hq))
  have hqpos : 0 < (q : ℝ) := hl.trans hql
  have hhpos : 0 < h := hqpos.trans hqh
  have hinj (z₁ : ℂ) (hz₁ : z₁ ∈ s) (z₂ : ℂ) (hz₂ : z₂ ∈ s)
      (he : (effectiveExponent (q : ℝ) z₁).re = (effectiveExponent (q : ℝ) z₂).re) : z₁ = z₂ := by
    simp only [effectiveExponent_re] at he
    by_cases heq : logN z₁ = logN z₂
    · apply same_log_and_re_of_positive_ordinate (hzS z₁ hz₁) (hzS z₂ hz₂) _ heq
      change Real.log ‖1 + z₁‖ = Real.log ‖1 + z₂‖ at heq
      rw [heq] at he
      linarith only [he]
    · exfalso
      apply htie
      apply Finset.mem_image.mpr
      refine ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr heq)).2
      dsimp only [logN] at he ⊢
      linarith only [he]
  have hnonres (z : ℂ) (hz : z ∈ s) (m : ℤ) :
      (effectiveExponent (q : ℝ) z).im * L ≠ (m : ℝ) * Real.pi := by
    intro he
    rw [effectiveExponent_im] at he
    have hargPos : 0 < Complex.arg (1 + z) := by
      have hnot : Complex.arg (1 + z) ≠ 0 := by
        intro eq
        have him := (Complex.arg_eq_zero_iff.mp eq).2
        simp only [Complex.add_im, Complex.one_im, zero_add] at him
        exact (hzS z hz).2.ne' him
      have hnonneg : 0 ≤ Complex.arg (1 + z) := Complex.arg_nonneg_iff.mpr (by
        simpa only [Complex.add_im, Complex.one_im, zero_add] using (hzS z hz).2.le)
      exact lt_of_le_of_ne hnonneg (Ne.symm hnot)
    have hzT : |z.im| ≤ T :=
      Finset.single_le_sum (f := fun w : ℂ => |w.im|) (fun w _ => abs_nonneg w.im) hz
    have hmb : |(m : ℝ)| ≤ (T + h * Real.pi) * L / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      calc
        |(m : ℝ)| * Real.pi = |(m : ℝ) * Real.pi| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
        _ = |(z.im - (q : ℝ) * Complex.arg (1 + z)) * L| := congrArg abs he.symm
        _ ≤ (T + h * Real.pi) * L := ?_
      rw [abs_mul, abs_of_pos hL]
      apply mul_le_mul_of_nonneg_right _ hL.le
      calc
        _ ≤ |z.im| + |(q : ℝ) * Complex.arg (1 + z)| := abs_sub _ _
        _ ≤ T + h * Real.pi := by
          rw [abs_of_pos (mul_pos hqpos hargPos)]
          exact add_le_add hzT (mul_le_mul hqh.le (Complex.arg_le_pi _) hargPos.le hhpos.le)
    have hmM : |(m : ℝ)| ≤ (M : ℝ) := hmb.trans (Int.le_ceil _)
    have hm : m ∈ Finset.Icc (-M) M := by
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hmM
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
    apply halias
    apply Finset.mem_image.mpr
    refine ⟨(z, m), Finset.mem_product.mpr ⟨hz, hm⟩, ?_⟩
    apply (div_eq_iff (mul_pos hargPos hL).ne').mpr
    change z.im * L - (m : ℝ) * Real.pi = (q : ℝ) * (Complex.arg (1 + z) * L)
    linarith only [he]
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image (fun z => (effectiveExponent (q : ℝ) z).re) hs
  obtain ⟨hzζ, hzpos⟩ := hzS z hz
  refine ⟨q, z, hql, hqh, hzζ, hzpos, ?_, hnonres z hz⟩
  intro w hw hwpos hwz
  by_cases hws : w ∈ s
  · exact lt_of_le_of_ne (hmax w hws) (fun he => hwz (hinj w hws z hz he))
  · obtain ⟨z₀, hz₀, hcut⟩ := hwindow hql.le hqh.le
    have hlow : (effectiveExponent (q : ℝ) w).re < (effectiveExponent (q : ℝ) z₀).re :=
      lt_of_not_ge (fun he => hws (hcut w hw hwpos he))
    exact hlow.trans_le (hmax z₀ hz₀)

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open D5.S3.Weil.Mertens.IntegratedExplicit (actualCoeff actualCoeff_hasSum)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
  (actualData actualZero actualOccurrenceEquiv actual_height_gt_fourteen)
open ConjectureMachines.Semantics.Riemann.VonMangoldtCount
  (IsNontrivialZetaZero mem_criticalStrip_of_isNontrivialZetaZero)
open Zeta23 (IsNontrivialZero)
open scoped ComplexConjugate Topology

/-- Critical-line scale for the Gamma observable. -/
def criticalExponent (a : ℝ) : ℝ := 1 / 2 - a * Real.log (3 / 2)

private theorem criticalExponent_pos {a : ℝ} (ha : 0 < a) (haMax : a ≤ 1 / 8) :
    0 < criticalExponent a := by
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have hm := mul_le_mul_of_nonneg_left hlog ha.le
  unfold criticalExponent
  linarith only [hm, haMax]

/-- Under RH the actual Gamma ramp has one bound for the whole parameter interval. -/
theorem uniform_actual_gamma_ramp_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a t : ℝ}, 0 < a → a ≤ 1 / 8 → 0 < t →
      |(gammaRampAverage a t).re| ≤ C * Real.exp (criticalExponent a * t) := by
  obtain ⟨B, hB⟩ := gamma_ramp_actual_expansion
  let mass : ℝ := ∑' k : ℕ, ‖actualCoeff k‖
  have hmass : 0 ≤ mass := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨max B 0 + mass, add_nonneg (le_max_right _ _) hmass, ?_⟩
  intro a t ha haMax ht
  let z (k : ℕ) := effectiveExponent a (actualZero k)
  let S := ∑' k : ℕ, actualCoeff k * Complex.exp (z k * (t : ℂ))
  have hle (k : ℕ) : (z k).re ≤ criticalExponent a := by
    let w := actualZero k
    have hw : IsNontrivialZero w := actualData.zero_isNontrivial (actualOccurrenceEquiv k).1
    have hre := hRH w hw.1 (Zeta23.IsNontrivialZero.not_trivial hw).1
      (Zeta23.IsNontrivialZero.not_trivial hw).2
    have hn : (3 / 2 : ℝ) ≤ ‖1 + w‖ := by
      have hn := Complex.re_le_norm (1 + w)
      simp only [Complex.add_re, Complex.one_re, hre] at hn
      linarith
    dsimp only [z]
    rw [effectiveExponent_re, show (actualZero k).re = (1 / 2 : ℝ) from hre]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) hn) ha.le) _
  have hS : ‖S‖ ≤ mass * Real.exp (criticalExponent a * t) := by
    apply tsum_of_norm_bounded
      (actualCoeff_hasSum.summable.norm.hasSum.mul_right (Real.exp (criticalExponent a * t)))
    intro k
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hle k) ht.le)) (norm_nonneg _)
  have hErr : ‖gammaRampAverage a t - S‖ ≤ B := hB ha ht
  have hexp : 1 ≤ Real.exp (criticalExponent a * t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (criticalExponent_pos ha haMax).le ht.le)
  calc
    _ ≤ ‖gammaRampAverage a t‖ := Complex.abs_re_le_norm _
    _ ≤ ‖gammaRampAverage a t - S‖ + ‖S‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (gammaRampAverage a t - S) S)
    _ ≤ max B 0 * Real.exp (criticalExponent a * t) +
        mass * Real.exp (criticalExponent a * t) := by
      apply add_le_add _ hS
      exact hErr.trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right (le_max_right _ _) hexp))
    _ = _ := by ring

private theorem exists_positive_ordinate_right_of_half (hNot : ¬ RiemannHypothesis) :
    ∃ z, IsNontrivialZero z ∧ 0 < z.im ∧ 1 / 2 < z.re := by
  have hright : ∃ w, IsNontrivialZero w ∧ 1 / 2 < w.re := by
    by_contra! h
    apply hNot
    intro w hw htr hw1
    have hstrip := mem_criticalStrip_of_isNontrivialZetaZero
      (show IsNontrivialZetaZero w from ⟨hw, htr, hw1⟩)
    have hz : IsNontrivialZero w := ⟨hw, hstrip⟩
    have hu := h w hz
    have hlow := h (Zeta23.reflect w) (Zeta23.zeta_reflect_zero w hz)
    simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re] at hlow
    linarith
  obtain ⟨w, hw, hwRe⟩ := hright
  have hheight := actual_height_gt_fourteen w
    (show D5.S3.Weil.ZeroSum.IsNontrivialZero w from hw)
  have him : w.im ≠ 0 := by
    intro he
    norm_num [he] at hheight
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact ⟨conj w, nontrivialZero_conj hw, by simpa using neg_pos.mpr hneg,
      by simpa using hwRe⟩
  · exact ⟨w, hw, hpos, hwRe⟩

/-- A zero to the right of the critical line gives a rational nonresonant
leader whose effective growth exponent strictly exceeds the critical bound. -/
theorem exists_fast_dyadic_leader_of_not_rh (hNot : ¬ RiemannHypothesis) :
    ∃ (q : ℚ) (z : ℂ), 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8 ∧
      IsNontrivialZero z ∧ 0 < z.im ∧
      criticalExponent (q : ℝ) < (effectiveExponent (q : ℝ) z).re ∧
      (∀ w, IsNontrivialZero w → 0 < w.im → w ≠ z →
        (effectiveExponent (q : ℝ) w).re < (effectiveExponent (q : ℝ) z).re) ∧
      (∀ m : ℤ, (effectiveExponent (q : ℝ) z).im * Real.log 2 ≠ (m : ℝ) * Real.pi) := by
  obtain ⟨w, hw, hwIm, hwRe⟩ := exists_positive_ordinate_right_of_half hNot
  let D := Real.log ‖1 + w‖ - Real.log (3 / 2)
  let b := min (1 / 8 : ℝ) ((w.re - 1 / 2) / (2 * (|D| + 1)))
  have hb : 0 < b := lt_min (by norm_num) (div_pos (sub_pos.mpr hwRe) (by positivity))
  obtain ⟨q, z, hq₁, hq₂, hz, hzIm, hmax, hnonres⟩ :=
    exists_rational_unique_dyadic_leader (half_pos hb) (half_lt_self hb)
  have hqpos : 0 < (q : ℝ) := (half_pos hb).trans hq₁
  have hqmax : (q : ℝ) ≤ 1 / 8 := hq₂.le.trans (min_le_left _ _)
  have hqD : (q : ℝ) * D ≤ (w.re - 1 / 2) / 2 := by
    calc
      _ ≤ (q : ℝ) * (|D| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self D]) hqpos.le
      _ ≤ ((w.re - 1 / 2) / (2 * (|D| + 1))) * (|D| + 1) :=
        mul_le_mul_of_nonneg_right (hq₂.le.trans (min_le_right _ _)) (by positivity)
      _ = _ := by field_simp
  have hwin : criticalExponent (q : ℝ) < (effectiveExponent (q : ℝ) w).re := by
    rw [criticalExponent, effectiveExponent_re]
    dsimp only [D] at hqD
    linarith only [hwRe, hqD]
  have hfinal : criticalExponent (q : ℝ) < (effectiveExponent (q : ℝ) z).re := by
    rcases eq_or_ne w z with rfl | hne
    · exact hwin
    · exact hwin.trans (hmax w hw hwIm hne)
  exact ⟨q, z, hqpos, hqmax, hz, hzIm, hfinal, hmax, hnonres⟩

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open Filter
open scoped Topology

private theorem norm_phase (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem phase_square_ne_one {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ) * Real.pi) :
    Complex.exp ((x : ℂ) * Complex.I) ^ 2 ≠ 1 := by
  intro he
  rw [pow_two, ← Complex.exp_add] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  rw [show (x : ℂ) * Complex.I + (x : ℂ) * Complex.I =
      ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (m : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring] at hm
  have hi := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_one, mul_zero, add_zero] at hi
  exact hx m (by linarith only [hi])

private theorem eventually_signed_block_violation {A τ ω : ℝ} {f : ℝ → ℝ}
    {c : ℂ} (hc : c ≠ 0) (hA : τ < A)
    (hω : ∀ m : ℤ, ω * Real.log 2 ≠ (m : ℝ) * Real.pi)
    (hlim : Tendsto (fun t : ℝ =>
      Real.exp (-A * t) * f t -
        2 * (c * Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)).re) atTop (𝓝 0))
    {ε C : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (N J₀ : ℕ), ∀ J ≥ J₀, ∃ j : ℕ, j < N ∧
      C * Real.exp (τ * ((J + j : ℕ) : ℝ) * Real.log 2) <
        ε * f (((J + j : ℕ) : ℝ) * Real.log 2) := by
  let L := Real.log 2
  let w := Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hw : ‖w‖ = 1 := norm_phase _
  have hw₂ : w ^ 2 ≠ 1 := phase_square_ne_one hω
  obtain ⟨N, hN⟩ := DyadicSingleFrequencyDraft.exists_uniform_two_sign_block hw hw₂
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have ht : Tendsto (fun j : ℕ => (j : ℝ) * L) atTop atTop := by
    simpa only [Function.comp_def, id_eq, mul_comm] using
      (tendsto_id.const_mul_atTop hL).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
  have herr : ∀ᶠ j : ℕ in atTop,
      |Real.exp (-A * ((j : ℝ) * L)) * f ((j : ℝ) * L) -
        2 * (c * w ^ j).re| < ‖c‖ / 8 := by
    have h := Metric.tendsto_nhds.mp (hlim.comp ht) (‖c‖ / 8) (by positivity)
    have he (j : ℕ) : Complex.exp (((j : ℝ) * L : ℝ) * (ω : ℂ) * Complex.I) = w ^ j := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simpa only [Function.comp_def, Real.dist_eq, sub_zero, he] using h
  have hdecay : Tendsto (fun j : ℕ => C * Real.exp (-(A - τ) * ((j : ℝ) * L))) atTop (𝓝 0) := by
    have hreal := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hA)))
    simpa only [Function.comp_def, id_eq, mul_zero] using (hreal.comp ht).const_mul C
  have hs : ∀ᶠ j : ℕ in atTop,
      C * Real.exp (-(A - τ) * ((j : ℝ) * L)) < ‖c‖ / 8 :=
    hdecay.eventually_lt_const (by positivity)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (herr.and hs)
  refine ⟨N, J₀, ?_⟩
  intro J hJ
  let d : ℂ := (c / (‖c‖ : ℂ)) * w ^ J
  have hd : ‖d‖ = 1 := by
    simp only [d, norm_mul, norm_div, norm_pow, hw, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hcn.le, div_self hcn.ne']
  have hfactor (j : ℕ) : c * w ^ (J + j) = (‖c‖ : ℂ) * (d * w ^ j) := by
    have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcn.ne'
    unfold d
    rw [pow_add]
    calc
      _ = c * (w ^ J * w ^ j) := rfl
      _ = (‖c‖ : ℂ) * (c / (‖c‖ : ℂ) * w ^ J * w ^ j) := by
        field_simp [hn]
  have hfind : ∃ j < N, ‖c‖ / 4 < ε * (2 * (c * w ^ (J + j)).re) := by
    rcases hε with rfl | rfl
    · obtain ⟨j, hj, hre⟩ := (hN d hd).1
      refine ⟨j, hj, ?_⟩
      rw [hfactor, Complex.re_ofReal_mul, one_mul]
      nlinarith only [mul_lt_mul_of_pos_left hre hcn]
    · obtain ⟨j, hj, hre⟩ := (hN d hd).2
      refine ⟨j, hj, ?_⟩
      rw [hfactor, Complex.re_ofReal_mul]
      nlinarith only [mul_lt_mul_of_pos_left hre hcn]
  obtain ⟨j, hj, hsignal⟩ := hfind
  refine ⟨j, hj, ?_⟩
  let t : ℝ := ((J + j : ℕ) : ℝ) * L
  obtain ⟨herror, hvanish⟩ := hJ₀ (J + j) (hJ.trans (Nat.le_add_right J j))
  have hactual : ‖c‖ / 8 < Real.exp (-A * t) * (ε * f t) := by
    have hlo := (abs_lt.mp herror).1
    have hhi := (abs_lt.mp herror).2
    rcases hε with rfl | rfl <;> dsimp only [t] at * <;> linarith only [hlo, hhi, hsignal]
  change C * Real.exp (τ * ((J + j : ℕ) : ℝ) * L) < ε * f t
  rw [mul_assoc]
  apply (mul_lt_mul_iff_right₀ (Real.exp_pos (-A * t))).mp
  calc
    _ = C * Real.exp (-(A - τ) * t) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ < _ := hvanish.trans hactual

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

/-- All rational Gamma parameters used in the exact dyadic schedule. -/
def GammaParameter := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8}

instance : Nonempty GammaParameter := ⟨⟨1 / 8, by norm_num⟩⟩

instance : Countable GammaParameter :=
  inferInstanceAs (Countable {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8})

/-- An exhaustive enumeration suffices for the square-block interleaving. -/
noncomputable def gammaParameterEnumeration : ℕ → GammaParameter :=
  Classical.choose (exists_surjective_nat GammaParameter)

theorem gammaParameterEnumeration_surjective : Function.Surjective gammaParameterEnumeration :=
  Classical.choose_spec (exists_surjective_nat GammaParameter)

noncomputable def gammaParameterAt (q : ℕ → GammaParameter) (j : ℕ) : ℝ :=
  ((q (DyadicSquareBlockDraft.parameterIndex j)).1 : ℝ)

/-- At exact dyadic scales, one fixed sign on arbitrarily late fixed power
windows of actual Gamma-averaged Robin ramps characterizes RH. -/
theorem rh_iff_cofinal_exact_dyadic_gamma_ramps (q : ℕ → GammaParameter)
    (hEnum : Function.Surjective q) {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * (gammaRampAverage (gammaParameterAt q j) ((j : ℝ) * Real.log 2)).re ≤
        C * Real.exp (criticalExponent (gammaParameterAt q j) * ((j : ℝ) * Real.log 2)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hRH
    obtain ⟨C, hC, hbound⟩ := uniform_actual_gamma_ramp_bound_of_rh hRH
    refine ⟨C, hC, fun J₀ => ⟨max J₀ 1, le_max_left _ _, ?_⟩⟩
    intro j hj _
    have hjpos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right J₀ 1).trans hj)
    have ht : 0 < (j : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hjpos) hlog
    have ha := (q (DyadicSquareBlockDraft.parameterIndex j)).2
    have h : |(gammaRampAverage (gammaParameterAt q j) ((j : ℝ) * Real.log 2)).re| ≤
        C * Real.exp (criticalExponent (gammaParameterAt q j) * ((j : ℝ) * Real.log 2)) :=
      hbound ha.1 ha.2 ht
    apply le_trans _ h
    rcases hε with rfl | rfl
    · simpa only [one_mul] using le_abs_self _
    · simpa only [neg_mul, one_mul] using neg_le_abs _
  · rintro ⟨C, hC, hwindows⟩
    by_contra hNot
    obtain ⟨a, z, hapos, hamax, hz, hzpos, hfast, hmax, hnonres⟩ :=
      exists_fast_dyadic_leader_of_not_rh hNot
    let a₀ : GammaParameter := ⟨a, hapos, hamax⟩
    obtain ⟨k, hk⟩ := hEnum a₀
    have hA : 0 < (effectiveExponent (a : ℝ) z).re :=
      (criticalExponent_pos hapos hamax).trans hfast
    obtain ⟨c, hc, hlim⟩ := gamma_ramp_tendsto_leading_pair hapos hz hzpos hmax hA
    obtain ⟨N, J₁, hviolate⟩ := eventually_signed_block_violation hc hfast hnonres hlim
      (C := C) hε
    obtain ⟨J₂, hblocks⟩ := DyadicSquareBlockDraft.eventually_contains_square_block k N hb
    obtain ⟨J, hJ, hwin⟩ := hwindows (max J₁ J₂)
    obtain ⟨m, hm, hmb, hlength, hblock⟩ := hblocks J ((le_max_right _ _).trans hJ)
    obtain ⟨i, hi, hbad⟩ := hviolate (m ^ 2) (((le_max_left _ _).trans hJ).trans hm)
    let j := m ^ 2 + i
    have hjLow : m ^ 2 ≤ j := Nat.le_add_right _ _
    have hjHigh : j < (m + 1) ^ 2 := by
      dsimp only [j]
      rw [show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring]
      omega
    have hjRe : (j : ℝ) ≤ b * (J : ℝ) :=
      (show (j : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) by exact_mod_cast hjHigh.le).trans hmb
    have hparam : gammaParameterAt q j = (a : ℝ) := by
      rw [gammaParameterAt, hblock j hjLow hjHigh, hk]
    have hw := hwin j (hm.trans hjLow) hjRe
    rw [hparam] at hw
    rw [mul_assoc] at hbad
    exact (not_lt_of_ge hw) hbad

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open Filter D5.S3.Weil.Mertens.IntegratedExplicit
open scoped BigOperators

/-- The finite arithmetic observable consists of the first dyadic Mangoldt
ramps and the explicit elementary centering integral. -/
def dyadicGammaArithmetic (a : ℝ) (j : ℕ) : ℝ :=
  let t := (j : ℝ) * Real.log 2
  (∑ n ∈ Finset.range (2 ^ j + 1), ∫ v : ℝ in Ioi 0,
    density a t v * mangoldtRamp n (Real.exp (t - v))) +
  (∫ v : ℝ in Ioi 0, density a t v *
    ((1 + Real.eulerMascheroniConstant - (t - v)) * Real.exp (t - v)))

theorem dyadicGammaArithmetic_eq {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 0 < j) :
    dyadicGammaArithmetic a j = (gammaRampAverage a ((j : ℝ) * Real.log 2)).re := by
  let t := (j : ℝ) * Real.log 2
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hj) (Real.log_pos (by norm_num))
  have hcalc := gamma_ramp_finite_prefix ha ht (v₀ := 0) le_rfl
  dsimp only at hcalc
  rw [sub_zero] at hcalc
  have he : Real.exp t = ((2 ^ j : ℕ) : ℝ) := by
    rw [show t = (j : ℝ) * Real.log 2 from rfl, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_cast
  rw [he, Nat.floor_natCast] at hcalc
  unfold gammaRampAverage
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
  exact hcalc.symm

/-- The finite causal Robin observable on the interleaved exact dyadic
lattice characterizes RH via one-sided cofinal power-window bounds. -/
theorem rh_iff_cofinal_finite_dyadic_gamma_arithmetic (q : ℕ → GammaParameter)
    (hEnum : Function.Surjective q) {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * dyadicGammaArithmetic (gammaParameterAt q j) j ≤
        C * Real.exp (criticalExponent (gammaParameterAt q j) * ((j : ℝ) * Real.log 2)) := by
  rw [rh_iff_cofinal_exact_dyadic_gamma_ramps q hEnum hε hb]
  constructor <;> rintro ⟨C, hC, hwin⟩
  all_goals
    refine ⟨C, hC, fun J₀ => ?_⟩
    obtain ⟨J, hJ, h⟩ := hwin (max J₀ 1)
    refine ⟨J, (le_max_left _ _).trans hJ, ?_⟩
    intro j hj hUpper
    have hjpos : 0 < j := Nat.zero_lt_one.trans_le ((le_max_right _ _).trans (hJ.trans hj))
    have ha : 0 < gammaParameterAt q j := (q (DyadicSquareBlockDraft.parameterIndex j)).2.1
    simpa only [dyadicGammaArithmetic_eq ha hjpos] using h j hj hUpper

end ScaleGammaSpectralDraft

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in (← Lean.collectAxioms ``ScaleGammaSpectralDraft.rh_iff_cofinal_finite_dyadic_gamma_arithmetic) do
    unless allowed.contains axiomName do
      throwError "nonstandard axiom {axiomName} in the exact cofinal dyadic Gamma criterion"
namespace ScaleGammaSpectralDraft

/-- An executable exhaustive enumeration of the rational parameters in
\((0,1/8]\), obtained from pairing two natural numbers. -/
def fastGammaParameterEnumeration (k : ℕ) : GammaParameter := by
  let m := (Nat.unpair k).1 + 1
  let n := (Nat.unpair k).2
  refine ⟨(m : ℚ) / (8 * (m : ℚ) + (n : ℚ)), ?_⟩
  push_cast
  have hm : 0 < (m : ℝ) := by
    dsimp only [m]
    positivity
  have hd : 0 < 8 * (m : ℝ) + (n : ℝ) := by positivity
  exact ⟨div_pos hm hd, (div_le_iff₀ hd).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩

theorem fastGammaParameterEnumeration_surjective :
    Function.Surjective fastGammaParameterEnumeration := by
  intro q
  rcases q with ⟨q, hqpos, hqmax⟩
  have hnum : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp hqpos)
  let m := q.num.natAbs
  have hm : 0 < m := by
    have h := Int.natAbs_of_nonneg hnum.le
    change (m : ℤ) = q.num at h
    exact_mod_cast (show (0 : ℤ) < (m : ℤ) by rw [h]; exact hnum)
  have hmz : (m : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
  have hmat : (m : ℚ) = (q.num : ℚ) := by exact_mod_cast hmz
  have hQ : q = (m : ℚ) / (q.den : ℚ) := by rw [hmat, Rat.num_div_den]
  have hmden : 8 * m ≤ q.den := by
    rw [hQ] at hqmax
    push_cast at hqmax
    have h : 8 * (m : ℝ) ≤ (q.den : ℝ) := by
      have h₁ := (div_le_iff₀ (show (0 : ℝ) < (q.den : ℝ) by exact_mod_cast q.den_pos)).mp hqmax
      linarith
    exact_mod_cast h
  let n := q.den - 8 * m
  have hAdd : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hd : 8 * m + n = q.den := Nat.add_sub_of_le hmden
  refine ⟨Nat.pair (m - 1) n, ?_⟩
  apply Subtype.ext
  change (((Nat.unpair (Nat.pair (m - 1) n)).1 + 1 : ℕ) : ℚ) /
    (8 * (((Nat.unpair (Nat.pair (m - 1) n)).1 + 1 : ℕ) : ℚ) +
      ((Nat.unpair (Nat.pair (m - 1) n)).2 : ℚ)) = q
  rw [Nat.unpair_pair, hAdd]
  rw [show 8 * (m : ℚ) + (n : ℚ) = (q.den : ℚ) by exact_mod_cast hd]
  exact hQ.symm

/-- The criterion for a concrete, computable sequence of rational parameters. -/
theorem rh_iff_cofinal_computable_dyadic_gamma_arithmetic {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * dyadicGammaArithmetic (gammaParameterAt fastGammaParameterEnumeration j) j ≤
        C * Real.exp (criticalExponent (gammaParameterAt fastGammaParameterEnumeration j) *
          ((j : ℝ) * Real.log 2)) :=
  rh_iff_cofinal_finite_dyadic_gamma_arithmetic fastGammaParameterEnumeration
    fastGammaParameterEnumeration_surjective hε hb

end ScaleGammaSpectralDraft

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in (← Lean.collectAxioms ``ScaleGammaSpectralDraft.rh_iff_cofinal_computable_dyadic_gamma_arithmetic) do
    unless allowed.contains axiomName do
      throwError "nonstandard axiom {axiomName} in the concrete dyadic Gamma sequence"
namespace ScaleGammaSpectralDraft

private theorem density_realLaplace {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < 1 + s) :
    (∫ v : ℝ in Ioi 0, density a u v * Real.exp (-s * v)) =
      Real.exp (-(a * u) * Real.log (1 + s)) := by
  have he (v : ℝ) : density a u v * Real.exp (-s * v) =
      (Real.Gamma (a * u))⁻¹ * (v ^ (a * u - 1) * Real.exp (-((1 + s) * v))) := by
    unfold density
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [he]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (mul_pos ha hu) hs,
    mul_comm _ (Real.Gamma _), ← mul_assoc,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos (mul_pos ha hu)).ne', one_mul,
    Real.rpow_def_of_pos (one_div_pos.mpr hs), one_div, Real.log_inv]
  congr 1
  ring

private theorem density_mul_exp_integrable {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < 1 + s) :
    IntegrableOn (fun v : ℝ => density a u v * Real.exp (-s * v)) (Ioi 0) := by
  have he (v : ℝ) : density a u v * Real.exp (-s * v) =
      (Real.Gamma (a * u))⁻¹ * (v ^ (a * u - 1) * Real.exp (-(1 + s) * v)) := by
    unfold density
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [he]
  exact ((gamma_absolute (mul_pos ha hu) hs).mono_set Ioi_subset_Ici_self).const_mul _

/-- The exact exponential tilt estimate for the mass below a logarithmic cutoff. -/
theorem gamma_short_real_moment {a u s t d : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hs : 0 < 1 + s) (hst : 0 < 1 + (s + t)) :
    (∫ v : ℝ in Ioc 0 (d * u), density a u v * Real.exp (-s * v)) ≤
      Real.exp ((t * d - a * Real.log (1 + (s + t))) * u) := by
  let f (v : ℝ) := density a u v * Real.exp (-s * v)
  let g (v : ℝ) := density a u v * Real.exp (-(s + t) * v)
  let μ := volume.restrict (Ioc 0 (d * u))
  have hf : Integrable f μ :=
    (density_mul_exp_integrable ha hu hs).mono_set Ioc_subset_Ioi_self
  have hg : IntegrableOn g (Ioi 0) := density_mul_exp_integrable ha hu hst
  calc
    _ = ∫ v : ℝ, f v ∂μ := rfl
    _ ≤ ∫ v : ℝ, Real.exp (t * d * u) * g v ∂μ := by
      refine integral_mono_ae hf ((hg.mono_set Ioc_subset_Ioi_self).const_mul _) ?_
      change ∀ᵐ v : ℝ ∂(volume.restrict (Ioc 0 (d * u))),
        f v ≤ Real.exp (t * d * u) * g v
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have hv' : v ∈ Ioc (0 : ℝ) (d * u) := hv
      have htv : t * v ≤ t * d * u := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hv'.2 ht
      have he : Real.exp (-s * v) ≤ Real.exp (t * d * u) * Real.exp (-(s + t) * v) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [htv]
      dsimp only [f, g]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left he (density_nonnegative ha hu hv'.1)
    _ = Real.exp (t * d * u) * ∫ v in Ioc 0 (d * u), g v := integral_const_mul _ _
    _ ≤ Real.exp (t * d * u) * ∫ v in Ioi 0, g v := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine setIntegral_mono_set hg ?_ (ae_of_all _ Ioc_subset_Ioi_self)
      change ∀ᵐ v : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ g v
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun v hv =>
        mul_nonneg (density_nonnegative ha hu hv) (Real.exp_nonneg _)
    _ = _ := by
      dsimp only [g]
      rw [density_realLaplace ha hu hst, ← Real.exp_add]
      congr 1
      ring

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit (actualH actualH_bound U_exp_continuous)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

/-- A strictly positive cutoff exponent using the strip of nontrivial zeros. -/
def unconditionalCutoffExponent (a : ℝ) : ℝ := Real.exp (-(2 / a))

private theorem unconditionalCutoffExponent_pos (a : ℝ) :
    0 < unconditionalCutoffExponent a := Real.exp_pos _

private theorem unconditionalCutoffExponent_lt_one {a : ℝ} (ha : 0 < a) :
    unconditionalCutoffExponent a < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact neg_lt_zero.mpr (div_pos (by norm_num) ha)

/-- Removing the small Gamma shifts down to a strict power cutoff changes
the actual ramp average by an absolute bounded quantity. -/
theorem gamma_ramp_unconditional_power_cutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a u : ℝ}, 0 < a → 0 < u →
      |(gammaRampAverage a u).re -
          ∫ v : ℝ in Ioi (unconditionalCutoffExponent a * u),
            density a u v * U (Real.exp (u - v))| ≤ C := by
  let B := rampErrorBound
  let M : ℝ := (101 / 100) * firstLiMass
  have hB : 0 ≤ B := by
    exact (norm_nonneg _).trans (ramp_error_bound 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) firstLiMass_pos.le
  have hU (y : ℝ) : |U (Real.exp y)| ≤ B + M * Real.exp (max y 0) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    calc
      _ ≤ ‖(U (Real.exp y) : ℂ) - actualH y‖ + ‖actualH y‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((U (Real.exp y) : ℂ) - actualH y) (actualH y)
      _ ≤ _ := add_le_add (ramp_error_bound y) (actualH_bound y)
  refine ⟨B + M, add_nonneg hB hM, ?_⟩
  intro a u ha hu
  let d := unconditionalCutoffExponent a
  let t := Real.exp (2 / a)
  have hd : 0 ≤ d := (unconditionalCutoffExponent_pos a).le
  have hdt : d < 1 := unconditionalCutoffExponent_lt_one ha
  have ht : 0 < t := Real.exp_pos _
  have hdt_mul : t * d = 1 := by
    dsimp only [d, t, unconditionalCutoffExponent]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let F (v : ℝ) := density a u v * U (Real.exp (u - v))
  let short := Ioc (0 : ℝ) (d * u)
  let long := Ioi (d * u)
  have hx : 0 ≤ d * u := mul_nonneg hd hu.le
  have hF : IntegrableOn F (Ioi 0) := by
    apply ((density_integrable ha hu).const_mul (B + M * Real.exp u)).mono'
    · have hmeasDensity : Measurable (density a u) := by unfold density; fun_prop
      exact (hmeasDensity.mul
        (U_exp_continuous.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv' : 0 < v := hv
      have hdom := (hU (u - v)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (max_le (sub_le_self _ hv'.le) hu.le)) hM) B)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonnegative ha hu hv), mul_comm (B + _)]
      exact mul_le_mul_of_nonneg_left hdom (density_nonnegative ha hu hv)
  have hShort : IntegrableOn F short := hF.mono_set Ioc_subset_Ioi_self
  have hLong : IntegrableOn F long := hF.mono_set (Ioi_subset_Ioi hx)
  have havg : (gammaRampAverage a u).re = ∫ v in Ioi 0, F v := by
    simp only [gammaRampAverage, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, F]
  rw [havg]
  change |(∫ v in Ioi 0, F v) - ∫ v in long, F v| ≤ B + M
  rw [← Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hShort hLong, add_sub_cancel_right]
  have hbase : IntegrableOn (density a u) short :=
    (density_integrable ha hu).mono_set Ioc_subset_Ioi_self
  have hweight : IntegrableOn (fun v => density a u v * Real.exp (-(1 : ℝ) * v)) short :=
    (density_mul_exp_integrable ha hu (by norm_num : (0 : ℝ) < 1 + 1)).mono_set Ioc_subset_Ioi_self
  have hsmall (v : ℝ) (hv : v ∈ short) :
      |F v| ≤ B * density a u v +
        (M * Real.exp u) * (density a u v * Real.exp (-(1 : ℝ) * v)) := by
    have hpos : 0 < v := hv.1
    have hvu : v ≤ u := hv.2.trans (mul_le_of_le_one_left hu.le hdt.le)
    have hbound := hU (u - v)
    rw [max_eq_left (sub_nonneg.mpr hvu)] at hbound
    have hnonneg := density_nonnegative ha hu (show v ∈ Ioi (0 : ℝ) from hpos)
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg hnonneg]
    calc
      _ ≤ density a u v * (B + M * Real.exp (u - v)) :=
        mul_le_mul_of_nonneg_left hbound hnonneg
      _ = _ := by rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul, one_mul]; ring
  have hMass : (∫ v in short, density a u v) ≤ 1 := by
    rw [← density_mass ha hu]
    refine setIntegral_mono_set (density_integrable ha hu) ?_ (ae_of_all _ Ioc_subset_Ioi_self)
    change ∀ᵐ v : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ density a u v
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun _ hv => density_nonnegative ha hu hv
  have hMoment : Real.exp u *
      (∫ v in short, density a u v * Real.exp (-(1 : ℝ) * v)) ≤ 1 := by
    have htilt := gamma_short_real_moment ha hu ht.le hd
      (by norm_num : (0 : ℝ) < 1 + 1) (show 0 < 1 + (1 + t) by positivity)
    have hlog : 2 / a ≤ Real.log (1 + (1 + t)) := by
      rw [← Real.log_exp (2 / a)]
      exact Real.log_le_log ht (by change t ≤ 1 + (1 + t); linarith)
    have hlog' := mul_le_mul_of_nonneg_left hlog ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at hlog'
    calc
      _ ≤ Real.exp u * Real.exp ((t * d - a * Real.log (1 + (1 + t))) * u) :=
        mul_le_mul_of_nonneg_left htilt (Real.exp_nonneg _)
      _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff, hdt_mul]
        have h := mul_le_mul_of_nonneg_right hlog' hu.le
        linarith only [h]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in short, ‖F v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in short, B * density a u v +
        (M * Real.exp u) * (density a u v * Real.exp (-(1 : ℝ) * v)) := by
      apply integral_mono_ae hShort.norm ((hbase.const_mul B).add (hweight.const_mul _))
      change ∀ᵐ v : ℝ ∂(volume.restrict (Ioc 0 (d * u))),
        ‖F v‖ ≤ B * density a u v +
          (M * Real.exp u) * (density a u v * Real.exp (-(1 : ℝ) * v))
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun v hv => by simpa only [Real.norm_eq_abs] using hsmall v hv
    _ ≤ B + M := by
      rw [integral_add (hbase.const_mul B) (hweight.const_mul _),
        integral_const_mul, integral_const_mul, mul_assoc]
      exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass hB)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMoment hM)

end ScaleGammaSpectralDraft
namespace ScaleGammaSpectralDraft

open D5.S3.Weil.Mertens.IntegratedExplicit (mangoldtRamp)
open scoped BigOperators

/-- A finite Gamma arithmetic observation with a strict power cutoff
at every fixed positive parameter. -/
def dyadicGammaPowerArithmetic (a : ℝ) (j : ℕ) : ℝ :=
  let u := (j : ℝ) * Real.log 2
  let v₀ := unconditionalCutoffExponent a * u
  let N := ⌊Real.exp (u - v₀)⌋₊ + 1
  (∑ n ∈ Finset.range N, ∫ v : ℝ in Ioi v₀,
    density a u v * mangoldtRamp n (Real.exp (u - v))) +
  (∫ v : ℝ in Ioi v₀, density a u v *
    ((1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v)))

theorem dyadicGammaPowerArithmetic_support_scale (a : ℝ) (j : ℕ) :
    Real.exp ((j : ℝ) * Real.log 2 -
        unconditionalCutoffExponent a * ((j : ℝ) * Real.log 2)) =
      (2 ^ j : ℝ) ^ (1 - unconditionalCutoffExponent a) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  ring

/-- RH is equivalent to the signed cofinal-window bound for the concrete
finite observable with the strictly smaller arithmetic cutoff. -/
theorem rh_iff_cofinal_power_cutoff_dyadic_gamma_arithmetic {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * dyadicGammaPowerArithmetic (gammaParameterAt fastGammaParameterEnumeration j) j ≤
        C * Real.exp (criticalExponent (gammaParameterAt fastGammaParameterEnumeration j) *
          ((j : ℝ) * Real.log 2)) := by
  obtain ⟨B, hB, hbound⟩ := gamma_ramp_unconditional_power_cutoff
  have hd (j : ℕ) (hj : 0 < j) :
      let a := gammaParameterAt fastGammaParameterEnumeration j
      |dyadicGammaArithmetic a j - dyadicGammaPowerArithmetic a j| ≤ B := by
    dsimp only
    let a := gammaParameterAt fastGammaParameterEnumeration j
    let u := (j : ℝ) * Real.log 2
    let d := unconditionalCutoffExponent a
    have ha : 0 < a := (fastGammaParameterEnumeration (DyadicSquareBlockDraft.parameterIndex j)).2.1
    have hu : 0 < u := mul_pos (Nat.cast_pos.mpr hj) (Real.log_pos (by norm_num))
    have hv₀ : 0 ≤ d * u := mul_nonneg (unconditionalCutoffExponent_pos a).le hu.le
    change |dyadicGammaArithmetic a j - dyadicGammaPowerArithmetic a j| ≤ B
    rw [dyadicGammaArithmetic_eq ha hj]
    have hprefix := gamma_ramp_finite_prefix ha hu hv₀
    change (∫ v in Ioi (d * u), density a u v *
      D5.S3.Arith.Robin.CompleteMertensPeak.U (Real.exp (u - v))) =
        dyadicGammaPowerArithmetic a j at hprefix
    rw [← hprefix]
    exact hbound ha hu
  have hUp (x y : ℝ) (h : |x - y| ≤ B) : ε * y ≤ ε * x + B := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    rcases hε with rfl | rfl <;> linarith only [hlo, hhi]
  have hDown (x y : ℝ) (h : |x - y| ≤ B) : ε * x ≤ ε * y + B := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    rcases hε with rfl | rfl <;> linarith only [hlo, hhi]
  rw [rh_iff_cofinal_computable_dyadic_gamma_arithmetic hε hb]
  constructor <;> rintro ⟨C, hC, hwin⟩
  all_goals
    refine ⟨C + B, add_nonneg hC hB, fun J₀ => ?_⟩
    obtain ⟨J, hJ, h⟩ := hwin (max J₀ 1)
    refine ⟨J, (le_max_left _ _).trans hJ, ?_⟩
    intro j hj hUpper
    have hjpos : 0 < j := Nat.zero_lt_one.trans_le ((le_max_right _ _).trans (hJ.trans hj))
    let a := gammaParameterAt fastGammaParameterEnumeration j
    have ha : 0 < a := (fastGammaParameterEnumeration (DyadicSquareBlockDraft.parameterIndex j)).2.1
    have haMax : a ≤ 1 / 8 := (fastGammaParameterEnumeration (DyadicSquareBlockDraft.parameterIndex j)).2.2
    let E := Real.exp (criticalExponent a * ((j : ℝ) * Real.log 2))
    have hE : 1 ≤ E :=
      Real.one_le_exp_iff.mpr (mul_nonneg (criticalExponent_pos ha haMax).le
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le))
    have hsource := h j hj hUpper
    have hdist := hd j hjpos
    have hshift : C * E + B ≤ (C + B) * E := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hB hE) _
  · exact (hUp _ _ hdist).trans ((add_le_add_left hsource B).trans hshift)
  · exact (hDown _ _ hdist).trans ((add_le_add_left hsource B).trans hshift)

end ScaleGammaSpectralDraft

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in (← Lean.collectAxioms ``ScaleGammaSpectralDraft.rh_iff_cofinal_power_cutoff_dyadic_gamma_arithmetic) do
    unless allowed.contains axiomName do
      throwError "nonstandard axiom {axiomName} in the exact finite Gamma power-cutoff theorem"
