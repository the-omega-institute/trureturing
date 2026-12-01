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
