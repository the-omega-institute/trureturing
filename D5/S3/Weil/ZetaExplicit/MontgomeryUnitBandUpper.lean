/- GID: D5/S3/Weil/ZetaExplicit/MontgomeryUnitBandUpper
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/MontgomeryUnitBandUpper
   mirror-E: none(waiver:analytic-explicit-formula)
   anchors: []
   utility: none
   digest: The actual Montgomery pair correlation has a uniform upper bound on the unit frequency band. -/

import D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
import D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy
import D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
import D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

namespace D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper

open Complex MeasureTheory Zeta23
open Zeta23.WeilEF (gammaR_bracket continuous_logDeriv_Gammaℝ_line)
open D5.S3.Weil.ZetaExplicit
open D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

noncomputable section

private theorem continuous_gammaBracket :
    Continuous (fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ)) := by
  have hΓ (r : ℝ) : (Zeta23.EF.gammaBracket r : ℂ) =
      logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + r * I) +
        logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + (-r : ℝ) * I) := by
    have h := (gammaR_bracket r).symm
    unfold Zeta23.EF.gammaBracket
    norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
      Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    convert h using 3 <;> (first | rfl | ring)
  simp_rw [hΓ]
  have hc := continuous_logDeriv_Gammaℝ_line (σ := 1/2) (by norm_num) (by norm_num)
  exact hc.add (hc.comp continuous_neg)

private theorem continuous_real_transform (x : ℝ) :
    Continuous (fun p : ℝ × ℝ => paperFT (montgomeryTest x p.1) (p.2 : ℂ)) := by
  simp_rw [montgomeryTest, shiftedTest_transform]
  have hLaplace (s : ℝ) : paperFT (fun r => (laplace r : ℂ)) (s : ℂ) =
      2 / (1 + (s : ℂ) ^ 2) := abs_exp_transform s
  simp_rw [hLaplace]
  have hd : Continuous (fun p : ℝ × ℝ => p.2 - p.1) :=
    continuous_snd.sub continuous_fst
  have hdC : Continuous (fun p : ℝ × ℝ => ((p.2 - p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hd
  refine ((continuous_const.mul hdC |>.mul continuous_const).cexp).mul
    (continuous_const.div (continuous_const.add (hdC.pow 2)) ?_)
  intro p
  have hp : (0 : ℝ) < 1 + (p.2 - p.1) ^ 2 := by positivity
  exact_mod_cast hp.ne'

private def gammaTerm (x t : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ,
    paperFT (montgomeryTest x t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)

private theorem gamma_stronglyMeasurable (x : ℝ) : StronglyMeasurable (gammaTerm x) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      paperFT (montgomeryTest x p.1) (p.2 : ℂ) * (Zeta23.EF.gammaBracket p.2 : ℂ)) :=
    (continuous_real_transform x).mul
      (continuous_gammaBracket.comp continuous_snd)
  exact stronglyMeasurable_const.mul
    (h.stronglyMeasurable.integral_prod_right' (ν := volume))

private theorem gamma_sq_integrable (x T : ℝ) (hx : 1 ≤ x) :
    IntervalIntegrable (fun t => ‖gammaTerm x t‖ ^ 2) volume 0 T := by
  let B := MontgomeryGammaRemainder.gammaRemainderBound
  let g (t : ℝ) := (Zeta23.EF.gammaBracket t : ℂ) / (x : ℂ)
  have hg : Continuous g := continuous_gammaBracket.div_const _
  have hint : IntervalIntegrable (fun t => (B + ‖g t‖) ^ 2) volume 0 T :=
    ((continuous_const.add hg.norm).pow 2).intervalIntegrable _ _
  refine hint.mono_fun' ((gamma_stronglyMeasurable x).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖gammaTerm x t‖ = ‖(gammaTerm x t - g t) + g t‖ := by rw [sub_add_cancel]
    _ ≤ ‖gammaTerm x t - g t‖ + ‖g t‖ := norm_add_le _ _
    _ ≤ B + ‖g t‖ := by
      have h := MontgomeryGammaRemainder.centered_gamma_integral_bound x t hx
      simpa [gammaTerm, g, B, MontgomeryGammaRemainder.centeredGammaResidual] using
        add_le_add_right h ‖g t‖

private theorem prime_sq_integrable (x T : ℝ) (hx : 1 ≤ x) :
    IntervalIntegrable (fun t => ‖∑' j, positivePrimeTerm x t j‖ ^ 2) volume 0 T ∧
    IntervalIntegrable (fun t => ‖∑' j, negativePrimeTerm x t j‖ ^ 2) volume 0 T := by
  obtain ⟨_, hp, hn, _⟩ := full_montgomery_explicit_formula x 0 hx
  constructor
  · apply (Continuous.pow (Continuous.norm _) 2).intervalIntegrable
    refine continuous_tsum (fun j => ?_) hp (fun j t => ?_)
    · unfold positivePrimeTerm
      fun_prop
    · unfold positivePrimeTerm
      simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, neg_zero, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one, le_refl]
  · apply (Continuous.pow (Continuous.norm _) 2).intervalIntegrable
    refine continuous_tsum (fun j => ?_) hn (fun j t => ?_)
    · unfold negativePrimeTerm
      fun_prop
    · unfold negativePrimeTerm
      simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one, le_refl]

private theorem pole_stronglyMeasurable (x : ℝ) (z : ℂ) :
    StronglyMeasurable (fun t : ℝ => paperFT (montgomeryTest x t) z) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      montgomeryTest x p.1 p.2 * Complex.exp (I * z * p.2)) := by
    unfold montgomeryTest shiftedTest laplace
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν := volume)

private def poleTerm (x t : ℝ) : ℂ :=
  paperFT (montgomeryTest x t) (I / 2) + paperFT (montgomeryTest x t) (-I / 2)

private theorem pole_sq_integrable (x T : ℝ) (hx : 1 ≤ x) :
    IntervalIntegrable (fun t => ‖poleTerm x t‖ ^ 2) volume 0 T := by
  let B := 2 * (Real.sqrt x + 1 / Real.sqrt x)
  have hm : StronglyMeasurable (poleTerm x) :=
    (pole_stronglyMeasurable x _).add (pole_stronglyMeasurable x _)
  refine (intervalIntegrable_const (c := (B / (3 / 4)) ^ 2)).mono_fun'
    (hm.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (MontgomeryPoleReflection.pole_pair_bound x t hx).1.trans ?_
  exact div_le_div_of_nonneg_left (show 0 ≤ B by dsimp [B]; positivity) (by norm_num) (by nlinarith)

private theorem four_component_bound (a b c d : ℂ) :
    ‖a - b - c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]
  calc
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ _ := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
        sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

private theorem full_energy_compare (x T : ℝ) (hx : 1 ≤ x) (hT : 0 ≤ T) :
    let Z (t : ℝ) := ∑' ρ, fullZeroTerm (Real.log x) t ρ
    let P (t : ℝ) := poleTerm x t
    let U (t : ℝ) := ∑' j, positivePrimeTerm x t j
    let V (t : ℝ) := ∑' j, negativePrimeTerm x t j
    let G (t : ℝ) := gammaTerm x t
    (∫ t in (0 : ℝ)..T, ‖Z t‖ ^ 2) ≤
      4 * ∫ t in (0 : ℝ)..T, (‖P t‖ ^ 2 + ‖U t‖ ^ 2 + ‖V t‖ ^ 2 + ‖G t‖ ^ 2) := by
  dsimp only
  let P (t : ℝ) := poleTerm x t
  let U (t : ℝ) := ∑' j, positivePrimeTerm x t j
  let V (t : ℝ) := ∑' j, negativePrimeTerm x t j
  let G (t : ℝ) := gammaTerm x t
  have hZ (t : ℝ) : (∑' ρ, fullZeroTerm (Real.log x) t ρ) = P t - U t - V t + G t :=
    (full_montgomery_explicit_formula x t hx).2.2.2.2
  simp_rw [hZ]
  obtain ⟨hU, hV⟩ := prime_sq_integrable x T hx
  have hR : IntervalIntegrable (fun t => 4 * (‖P t‖^2 + ‖U t‖^2 + ‖V t‖^2 + ‖G t‖^2))
      volume 0 T := (((pole_sq_integrable x T hx).add hU).add hV |>.add
        (gamma_sq_integrable x T hx)).const_mul 4
  have hPm : StronglyMeasurable P :=
    (pole_stronglyMeasurable x _).add (pole_stronglyMeasurable x _)
  have hUm : StronglyMeasurable U := by
    apply StronglyMeasurable.tsum
    intro j
    unfold positivePrimeTerm
    exact Continuous.stronglyMeasurable (by fun_prop)
  have hVm : StronglyMeasurable V := by
    apply StronglyMeasurable.tsum
    intro j
    unfold negativePrimeTerm
    exact Continuous.stronglyMeasurable (by fun_prop)
  have hL : IntervalIntegrable (fun t => ‖P t - U t - V t + G t‖^2) volume 0 T := by
    apply hR.mono_fun'
      (((hPm.sub hUm).sub hVm |>.add (gamma_stronglyMeasurable x)).norm.pow 2).aestronglyMeasurable
    filter_upwards with t
    change ‖‖P t - U t - V t + G t‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact four_component_bound _ _ _ _
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT hL hR (fun t _ => four_component_bound _ _ _ _)

private theorem pole_energy_bound (x T : ℝ) (hx : 1 ≤ x) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖poleTerm x t‖ ^ 2) ≤
      (Real.pi / 2) * ((8 / 3 : ℝ) * (Real.sqrt x + 1 / Real.sqrt x)) ^ 2 := by
  let B := ((8 / 3 : ℝ) * (Real.sqrt x + 1 / Real.sqrt x)) ^ 2
  have hB : 0 ≤ B := sq_nonneg _
  have hcont : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) := by
    rw [show (fun t : ℝ => (1 + t ^ 2)⁻¹) = (fun t : ℝ => 1 / (1 + t ^ 2)) by simp [one_div]]
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by positivity)
  have hi : IntervalIntegrable (fun t : ℝ => B * (1 + t ^ 2)⁻¹) volume 0 T :=
    (hcont.intervalIntegrable _ _).const_mul B
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, B * (1 + t ^ 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on hT (pole_sq_integrable x T hx) hi
      intro t _
      have hp := (MontgomeryPoleReflection.pole_pair_bound x t hx).1
      have hsq : 0 ≤ t^2 := sq_nonneg t
      have h₁ : 0 < t^2 + (3 / 4 : ℝ) := by positivity
      have h₂ : 0 < 1 + t^2 := by positivity
      have hscale : 0 ≤ Real.sqrt x + 1 / Real.sqrt x := by positivity
      have hcost : (2 * (Real.sqrt x + 1 / Real.sqrt x) / (t^2 + 3/4)) ^ 2
          ≤ B * (1 + t^2)⁻¹ := by
        dsimp only [B]
        rw [div_pow, ← div_eq_mul_inv]
        have hd : (3 / 4 : ℝ)^2 * (1 + t^2) ≤ (t^2 + 3/4)^2 := by
          nlinarith [sq_nonneg (t^2)]
        apply (div_le_div_iff₀ (by positivity) h₂).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hd
          (sq_nonneg ((8 / 3 : ℝ) * (Real.sqrt x + 1 / Real.sqrt x)))]
      exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans hcost
    _ = B * Real.arctan T := by
      rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    _ ≤ _ := by
      rw [mul_comm (Real.pi / 2)]
      exact mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two T).le hB

private theorem reflected_energy_bound (x T : ℝ) (hx : 1 ≤ x) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖∑' j, negativePrimeTerm x t j‖ ^ 2) ≤
      T * (((-deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re / x) ^ 2) := by
  let B := (-deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re / x
  calc
    _ ≤ ∫ _t in (0 : ℝ)..T, B^2 := by
      apply intervalIntegral.integral_mono_on hT (prime_sq_integrable x T hx).2 intervalIntegrable_const
      intro t _
      exact pow_le_pow_left₀ (norm_nonneg _) (MontgomeryPoleReflection.reflected_prime_bound x t hx).1 2
    _ = _ := by simp [B, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private theorem gamma_bracket_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) T,
      |Zeta23.EF.gammaBracket t| ≤ C * Real.log (T + 2) + |Real.log Real.pi| := by
  obtain ⟨C, hC, h⟩ := Zeta23.WeilEF.digamma_growth_strip
  refine ⟨C, hC, ?_⟩
  intro T hT t ht
  let z : ℂ := 1 / 4 + I * (t : ℂ) / 2
  have hre : z.re = 1 / 4 := by norm_num [z, Complex.div_re, Complex.mul_re, Complex.mul_im]
  have him : z.im = t / 2 := by norm_num [z, Complex.div_im, Complex.mul_re, Complex.mul_im]
  have hlog : Real.log (2 + |z.im|) ≤ Real.log (T + 2) := by
    rw [him, abs_of_nonneg (div_nonneg ht.1 (by norm_num) : (0 : ℝ) ≤ t / 2)]
    exact Real.log_le_log (by linarith [ht.1]) (by linarith [ht.1, ht.2])
  calc
    _ ≤ |(Complex.digamma z).re| + |Real.log Real.pi| := abs_sub _ _
    _ ≤ _ := by
      have hz := (Complex.abs_re_le_norm (Complex.digamma z)).trans
        ((h z (by rw [hre]) (by rw [hre]; norm_num)).trans
          (mul_le_mul_of_nonneg_left hlog hC.le))
      linarith

private theorem gamma_energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (0 : ℝ), ∀ x ≥ (1 : ℝ),
      (∫ t in (0 : ℝ)..T, ‖gammaTerm x t‖ ^ 2) ≤ T *
        (MontgomeryGammaRemainder.gammaRemainderBound +
          (C * Real.log (T + 2) + |Real.log Real.pi|) / x) ^ 2 := by
  obtain ⟨C, hC, hbracket⟩ := gamma_bracket_bound
  refine ⟨C, hC, ?_⟩
  intro T hT x hx
  let D := MontgomeryGammaRemainder.gammaRemainderBound +
    (C * Real.log (T + 2) + |Real.log Real.pi|) / x
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ ∫ _t in (0 : ℝ)..T, D ^ 2 := by
      apply intervalIntegral.integral_mono_on hT (gamma_sq_integrable x T hx) intervalIntegrable_const
      intro t ht
      apply pow_le_pow_left₀ (norm_nonneg _)
      let g := ((Zeta23.EF.gammaBracket t / x : ℝ) : ℂ)
      have hc := MontgomeryGammaRemainder.centered_gamma_integral_bound x t hx
      change ‖gammaTerm x t - g‖ ≤ MontgomeryGammaRemainder.gammaRemainderBound at hc
      have hg : ‖g‖ ≤ (C * Real.log (T + 2) + |Real.log Real.pi|) / x := by
        dsimp only [g]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx0]
        exact div_le_div_of_nonneg_right (hbracket T hT t ht) hx0.le
      calc
        ‖gammaTerm x t‖ = ‖(gammaTerm x t - g) + g‖ := by rw [sub_add_cancel]
        _ ≤ ‖gammaTerm x t - g‖ + ‖g‖ := norm_add_le _ _
        _ ≤ D := add_le_add hc hg
    _ = _ := by simp [D, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData)
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula (zeroEquiv multiplicity_eq_zeroMult)

private def localizationTerm (x t : ℝ) (n : ℕ) : ℂ :=
  let ρ := zetaZeroData.zero n
  let δ := ρ.re - 1 / 2
  (zetaZeroData.multiplicity n : ℂ) *
    (2 * (x : ℂ) ^ ((δ : ℂ) + ρ.im * Complex.I) /
      (1 + ((t - ρ.im : ℝ) + (δ : ℂ) * Complex.I) ^ 2))

private def configEquiv : ℕ ≃ zetaZeroConfig.carrier := zeroEquiv zetaZeroData

private theorem fullZeroTerm_eq (x t : ℝ) (hx : 0 < x) (n : ℕ) :
    fullZeroTerm (Real.log x) t (configEquiv n) =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * localizationTerm x t n := by
  let ρ := zetaZeroData.zero n
  have hline : ρ.re = 1 / 2 :=
    RH_implies_on_line riemannHypothesis ((zeroEquiv zetaZeroData n).property)
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold fullZeroTerm localizationTerm
  dsimp only
  rw [zetaZeroConfig_mult]
  change (zeroMult ρ : ℂ) * _ = _
  rw [← multiplicity_eq_zeroMult zetaZeroData n]
  change _ = _ * ((zetaZeroData.multiplicity n : ℂ) *
    (2 * (x : ℂ) ^ (((ρ.re - 1 / 2 : ℝ) : ℂ) + ρ.im * I) /
      (1 + ((t - ρ.im : ℝ) + ((ρ.re - 1 / 2 : ℝ) : ℂ) * I) ^ 2)))
  have hρ : (configEquiv n : ℂ) = ρ := rfl
  rw [hρ]
  rw [hline, sub_self, Complex.ofReal_zero, zero_add, zero_mul, add_zero,
    Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le]
  push_cast
  rw [show I * ((ρ.im : ℂ) - t) * (Real.log x : ℂ) =
    (-I * (t : ℂ) * Real.log x) + (Real.log x : ℂ) * ((ρ.im : ℂ) * I) by ring,
    Complex.exp_add,
    show ((ρ.im : ℂ) - t) ^ 2 = ((t : ℂ) - ρ.im) ^ 2 by ring]
  ring

private theorem full_zero_eq_phase (x t : ℝ) (hx : 1 ≤ x) :
    (∑' ρ, fullZeroTerm (Real.log x) t ρ) =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) *
        ∑' n, localizationTerm x t n := by
  rw [← configEquiv.tsum_eq (fullZeroTerm (Real.log x) t)]
  simp_rw [fullZeroTerm_eq x t (by linarith : 0 < x), tsum_mul_left]

private theorem norm_phase_shift (x t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

open Real

private theorem log_T_bounds (T : ℝ) (hT : 2 ≤ T) :
    0 < Real.log T ∧ Real.log (T + 2) ≤ 2 * Real.log T ∧ Real.log (T + 3) ^ 3 ≤ 108 * (T * Real.log T) := by
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := log_pos (by linarith)
  have h₂ : Real.log (T + 2) ≤ 2 * Real.log T := by
    rw [← show Real.log (T ^ 2) = 2 * Real.log T by simp [log_pow]]
    exact log_le_log (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T + 1 by linarith)])
  have h₃ : Real.log (T + 3) ≤ 3 * Real.log T := by
    rw [← show Real.log (T ^ 3) = 3 * Real.log T by simp [log_pow]]
    have hsq : T + 2 ≤ T ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T + 1 by linarith)]
    refine log_le_log (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right hsq hT0.le, sq_nonneg (T - 2)]
  have hs : 0 < Real.sqrt T := sqrt_pos.mpr hT0
  have hLs : Real.log T ≤ 2 * Real.sqrt T := by
    have hslog := log_le_sub_one_of_pos hs
    rw [log_sqrt hT0.le] at hslog
    linarith
  have hLsq : Real.log T ^ 2 ≤ 4 * T := by
    have h := pow_le_pow_left₀ hL.le hLs 2
    rw [mul_pow, sq_sqrt hT0.le] at h
    norm_num at h
    exact h
  refine ⟨hL, h₂, ?_⟩
  calc
    _ ≤ (3 * Real.log T) ^ 3 := pow_le_pow_left₀ (log_nonneg (by linarith)) h₃ 3
    _ = 27 * Real.log T * Real.log T ^ 2 := by ring
    _ ≤ 27 * Real.log T * (4 * T) :=
      mul_le_mul_of_nonneg_left hLsq (by positivity)
    _ = _ := by ring

private theorem forward_scale_bound (x T : ℝ) (hx : 1 ≤ x) (hxT : x ≤ T) (hT2 : 2 ≤ T) :
    (T + x) * Real.log (2 * x) ≤ 4 * (T * Real.log T) := by
  have hlog : Real.log (2 * x) ≤ 2 * Real.log T := by
    rw [← show Real.log (T ^ 2) = 2 * Real.log T by simp [log_pow]]
    exact log_le_log (by positivity)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hT2) (show 0 ≤ T by linarith)])
  calc
    _ ≤ (2 * T) * (2 * Real.log T) :=
      mul_le_mul (by linarith) hlog (log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring

private theorem energy_scale_bounds (B C A x T : ℝ) (hx : 1 ≤ x)
    (hxT : x ≤ T) (hT : 2 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    let L := Real.log T
    let E := (T * L) * (1 + L / x ^ 2)
    (π / 2) * ((8 / 3 : ℝ) * (Real.sqrt x + 1 / Real.sqrt x)) ^ 2 ≤
      (π / 2 * (16 / 3 : ℝ) ^ 2 / Real.log 2) * E ∧
    T * (A / x) ^ 2 ≤ (A ^ 2 / Real.log 2) * E ∧
    T * (B + (C * Real.log (T + 2) + |Real.log π|) / x) ^ 2 ≤
      (2 * B ^ 2 / Real.log 2 + 2 * (2 * C + |Real.log π| / Real.log 2)^2) * E := by
  dsimp only
  let L := Real.log T
  let E := T * L * (1 + L / x ^ 2)
  let K := 2 * C + |Real.log π| / Real.log 2
  have hx0 : 0 < x := by linarith
  have hT0 : 0 ≤ T := by linarith
  have h2 : 0 < Real.log 2 := log_pos (by norm_num)
  have hL : Real.log 2 ≤ L := log_le_log (by norm_num) hT
  have hL0 : 0 ≤ L := h2.le.trans hL
  have hexpand : E = T * L + T * (L / x) ^ 2 := by
    dsimp only [E]
    field_simp
  have hE₁ : T * L ≤ E := by
    rw [hexpand]
    exact le_add_of_nonneg_right (by positivity)
  have hE₂ : T * (L / x)^2 ≤ E := by
    rw [hexpand]
    exact le_add_of_nonneg_left (mul_nonneg hT0 hL0)
  have hTE : T ≤ E / Real.log 2 := (le_div_iff₀ h2).mpr
    ((mul_le_mul_of_nonneg_left hL hT0).trans hE₁)
  have hsqrt : 1 ≤ Real.sqrt x := by simpa using sqrt_le_sqrt hx
  have hinv : 1 / Real.sqrt x ≤ Real.sqrt x := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt x)).mpr
    simpa only [← sq, sq_sqrt hx0.le] using hx
  refine ⟨?_, ?_, ?_⟩
  · have hsc : (8 / 3 : ℝ) * (Real.sqrt x + 1 / Real.sqrt x) ≤ (16 / 3 : ℝ) * Real.sqrt x := by linarith
    calc
      _ ≤ (π / 2) * ((16 / 3 : ℝ) * Real.sqrt x)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsc 2) (by positivity)
      _ = (π / 2 * (16 / 3 : ℝ)^2) * x := by rw [mul_pow, sq_sqrt hx0.le, mul_assoc]
      _ ≤ (π / 2 * (16 / 3 : ℝ)^2) * (E / Real.log 2) :=
        mul_le_mul_of_nonneg_left (hxT.trans hTE) (by positivity)
      _ = _ := by change _ = _ * E; ring
  · have hdiv : A / x ≤ A := (div_le_iff₀ hx0).mpr (by nlinarith [mul_nonneg hA (sub_nonneg.mpr hx)])
    calc
      _ ≤ T * A ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2) hT0
      _ ≤ (E / Real.log 2) * A ^ 2 := mul_le_mul_of_nonneg_right hTE (sq_nonneg _)
      _ = _ := by change _ = _ * E; ring
  · have hTaux := (log_T_bounds T hT).2.1
    have hc : C * Real.log (T + 2) + |Real.log π| ≤ K * L := by
      have ha : |Real.log π| ≤ (|Real.log π| / Real.log 2) * L := by
        calc
          _ = (|Real.log π| / Real.log 2) * Real.log 2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      dsimp only [K]
      nlinarith [mul_le_mul_of_nonneg_left hTaux hC]
    have hC' : (C * Real.log (T + 2) + |Real.log π|) / x ≤ K * (L / x) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hc hx0.le
    have hb : 0 ≤ B + (C * Real.log (T + 2) + |Real.log π|) / x := by
      exact add_nonneg hB (div_nonneg (add_nonneg (mul_nonneg hC (log_nonneg (by linarith))) (abs_nonneg _)) hx0.le)
    calc
      _ ≤ T * (B + K * (L / x)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (add_le_add_right hC' B) 2) hT0
      _ ≤ T * (2 * B^2 + 2 * (K * (L / x))^2) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (B - K * (L / x))]) hT0
      _ = 2 * B^2 * T + 2 * K^2 * (T * (L / x)^2) := by ring
      _ ≤ 2 * B^2 * (E / Real.log 2) + 2 * K^2 * E := by
        exact add_le_add (mul_le_mul_of_nonneg_left hTE (by positivity))
          (mul_le_mul_of_nonneg_left hE₂ (by positivity))
      _ = _ := by change _ = (2 * B ^ 2 / Real.log 2 + 2 * K ^ 2) * E; ring

private theorem raw_full_energy_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ (2 : ℝ), ∀ x ≥ (1 : ℝ), x ≤ T →
      (∫ t in (0 : ℝ)..T, ‖∑' ρ, fullZeroTerm (Real.log x) t ρ‖ ^ 2) ≤
        C * (T * Real.log T * (1 + Real.log T / x ^ 2)) := by
  obtain ⟨C, hC, hΓ⟩ := gamma_energy_bound
  let B := MontgomeryGammaRemainder.gammaRemainderBound
  let A := (-deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re
  let p := 288 * Real.pi * (Real.log 4 + 4)
  let a := Real.pi / 2 * (16 / 3 : ℝ) ^ 2 / Real.log 2
  let b := A ^ 2 / Real.log 2
  let c := 2 * B ^ 2 / Real.log 2 + 2 * (2 * C + |Real.log Real.pi| / Real.log 2)^2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨4 * (a + 4 * p + b + c), by dsimp only [a]; positivity, ?_⟩
  intro T hT x hx hxt
  have hT0 : 0 ≤ T := by linarith
  let E := T * Real.log T * (1 + Real.log T / x^2)
  have hL : 0 < Real.log T := (log_T_bounds T hT).1
  have hE : T * Real.log T ≤ E := by dsimp only [E]; nlinarith [show 0 ≤ T * Real.log T * (Real.log T / x^2) by positivity]
  have hB : 0 ≤ B := (norm_nonneg _).trans
    (MontgomeryGammaRemainder.centered_gamma_integral_bound x 0 hx)
  have hA : 0 ≤ A := by
    have h := (MontgomeryPoleReflection.reflected_prime_bound 1 0 (by norm_num)).2
    simpa [A] using (norm_nonneg _).trans_eq h
  obtain ⟨haE, hbE, hcE⟩ := energy_scale_bounds B C A x T hx hxt hT hB hC.le hA
  have hpE := (MontgomeryForwardPrimeEnergy.positive_prime_mean_square hx hT).trans
    (show p * (T + x) * Real.log (2 * x) ≤ (4 * p) * E by
      rw [mul_assoc]
      calc
        _ ≤ p * (4 * (T * Real.log T)) :=
          mul_le_mul_of_nonneg_left (forward_scale_bound x T hx hxt hT) hp
        _ ≤ p * (4 * E) := by gcongr
        _ = _ := by ring)
  have hP := (pole_energy_bound x T hx hT0).trans haE
  have hN := (reflected_energy_bound x T hx hT0).trans hbE
  have hG := (hΓ T hT0 x hx).trans hcE
  have hcmp := full_energy_compare x T hx hT0
  dsimp only at hcmp
  obtain ⟨hu, hv⟩ := prime_sq_integrable x T hx
  have hpint := pole_sq_integrable x T hx
  have hgint := gamma_sq_integrable x T hx
  rw [intervalIntegral.integral_add ((hpint.add hu).add hv) hgint,
    intervalIntegral.integral_add (hpint.add hu) hv, intervalIntegral.integral_add hpint hu] at hcmp
  change _ ≤ 4 * (a + 4 * p + b + c) * E
  have horizon := add_le_add (add_le_add (add_le_add hP hpE) hN) hG
  calc
    _ ≤ _ := hcmp
    _ ≤ 4 * (a * E + (4 * p) * E + b * E + c * E) :=
      mul_le_mul_of_nonneg_left horizon (by norm_num)
    _ = _ := by ring

open D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior (actual_montgomery_full_zero_energy)
open D5.S3.Analytic.Oscillation.MontgomeryWindow (montgomery)
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum (zetaSpectrum)

/-- A uniform upper bound for the actual pair correlation on the unit frequency band. -/
theorem actual_montgomery_unit_band_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (2 : ℝ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
      montgomery (zetaSpectrum riemannHypothesis) α T ≤
        C * (1 + Real.log T * Real.exp (-2 * α * Real.log T)) := by
  obtain ⟨C, hC, henergy⟩ := raw_full_energy_upper
  obtain ⟨D, hD, hloc⟩ := actual_montgomery_full_zero_energy
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨C + 108 * P * D, by positivity, ?_⟩
  intro T hT α hα
  let L := Real.log T
  let x := Real.exp (α * L)
  have hL : 0 < L := (log_T_bounds T hT).1
  have hT0 : 0 < T := by linarith
  have hTL : 0 < T * L := mul_pos hT0 hL
  have hx : 1 ≤ x := by
    dsimp only [x]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hα.1 hL.le)
  have hxT : x ≤ T := by
    dsimp only [x]
    rw [← Real.exp_log hT0]
    exact Real.exp_le_exp.mpr (by change α * L ≤ L; simpa only [one_mul] using mul_le_mul_of_nonneg_right hα.2 hL.le)
  have hαx : Real.log x / L = α := by
    dsimp only [x]
    rw [Real.log_exp, mul_div_cancel_right₀ _ hL.ne']
  have hphase (t : ℝ) :
      ‖∑' n, localizationTerm x t n‖ ^ 2 =
        ‖∑' ρ, fullZeroTerm (Real.log x) t ρ‖ ^ 2 := by
    rw [full_zero_eq_phase x t hx, norm_mul, norm_phase_shift, one_mul]
  have h := hloc T hT x hx
  dsimp only at h
  change |T * L / P * montgomery (zetaSpectrum riemannHypothesis) (Real.log x / L) T -
    P⁻¹ * (∫ t in (0 : ℝ)..T, ‖∑' n, localizationTerm x t n‖ ^ 2)| ≤
      D * Real.log (T + 3)^3 at h
  simp_rw [hαx, hphase] at h
  let F := montgomery (zetaSpectrum riemannHypothesis) α T
  let Z := ∫ t in (0 : ℝ)..T, ‖∑' ρ, fullZeroTerm (Real.log x) t ρ‖ ^ 2
  have hupper : T * L / P * F ≤ P⁻¹ * Z + D * Real.log (T + 3)^3 := by
    linarith [(le_abs_self _).trans h]
  have hupper' := mul_le_mul_of_nonneg_left hupper hP.le
  have hbound : T * L * F ≤ Z + P * D * Real.log (T + 3)^3 := by
    have hleft : P * (T * L / P * F) = T * L * F := by field_simp
    have hright : P * (P⁻¹ * Z + D * Real.log (T + 3)^3) =
        Z + P * D * Real.log (T + 3)^3 := by field_simp
    rwa [hleft, hright] at hupper'
  have herr := mul_le_mul_of_nonneg_left (log_T_bounds T hT).2.2 (mul_nonneg hP.le hD.le)
  have hz := henergy T hT x hx hxT
  let R := 1 + L / x^2
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg hL.le (sq_nonneg x))
  have htR : T * L ≤ T * L * R := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hTL.le
  have hfin : T * L * F ≤ (T * L) * ((C + 108 * P * D) * R) := by
    have hh : P * D * Real.log (T + 3)^3 ≤ 108 * P * D * (T * L * R) := by
      calc
        _ ≤ P * D * (108 * (T * L)) := herr
        _ ≤ P * D * (108 * (T * L * R)) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ Z + P * D * Real.log (T + 3)^3 := hbound
      _ ≤ C * (T * L * R) + 108 * P * D * (T * L * R) := add_le_add hz hh
      _ = _ := by ring
  have hr : R = 1 + Real.log T * Real.exp (-2 * α * Real.log T) := by
    dsimp [R, x, L]
    rw [div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
    push_cast
    congr 2
    ring
  change F ≤ (C + 108 * P * D) * _
  rw [← hr]
  exact (mul_le_mul_iff_right₀ hTL).mp hfin

end

end D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper
