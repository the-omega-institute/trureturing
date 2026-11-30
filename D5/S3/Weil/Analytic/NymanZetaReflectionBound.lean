/- GID: D5/S3/Weil/Analytic/NymanZetaReflectionBound
   generality: G
   mirror-B: D5/B/S3/Weil/Analytic/NymanZetaReflectionBound
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform control of the reflected zeta factor near the critical line. -/

import D5.S3.Weil.ZetaExplicit.GammaRBracket
import D5.S3.Weil.ZetaExplicit.XiLogDeriv
import D5.S3.Weil.ZetaGamma.GammaStirlingVert
import D5.S3.Weil.ZetaSeam.ZetaReflect
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

/-! The horizontal logarithmic derivative estimates the Gamma factor in the zeta reflection. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Analytic.NymanZetaReflectionBound

open Complex
open scoped ComplexConjugate RealInnerProductSpace

private theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f' / f x).re x := by
  have hNorm : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hd := (hf.norm_sq.log (pow_ne_zero 2 hNorm)).const_mul (1 / 2 : ℝ)
  convert hd using 1
  · funext y
    rw [Real.log_pow]
    ring
  · rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    change (f' / f x).re = (1 / 2 : ℝ) * (2 * (f' * conj (f x)).re / ‖f x‖ ^ 2)
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring

private theorem gammaOnLine_hasDerivAt_log_norm (t a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun u : ℝ => Real.log ‖Gammaℝ ((u : ℂ) + (t : ℂ) * I)‖)
      (logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)).re a := by
  have ha' : 0 < ((a : ℂ) + (t : ℂ) * I).re := by simpa using ha
  have hf := (Zeta23.WeilEF.differentiableAt_Gammaℝ ha').hasDerivAt.comp
    (a : ℂ) ((hasDerivAt_id (a : ℂ)).add_const ((t : ℂ) * I))
  have hfR := hf.comp_ofReal
  simp only [mul_one, id_eq] at hfR
  simpa only [logDeriv_apply, Function.comp_apply] using
    hasDerivAt_log_norm hfR (Gammaℝ_ne_zero_of_re_pos ha')

private theorem logDeriv_Gammaℝ_re_upper (t a : ℝ) (ht : 1 ≤ |t|)
    (ha₀ : 1 / 4 ≤ a) (ha₁ : a ≤ 3 / 4) :
    (logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)).re ≤
      Real.log (1 + |t|) / 2 + 10 := by
  have ha : 0 < ((a : ℂ) + (t : ℂ) * I).re := by
    simp
    linarith
  have htHalf : 1 / 2 ≤ |t / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hψ := Zeta23.StirlingVert.re_digamma_stirling'
    (a := a / 2) (by linarith) (by linarith) htHalf
  have hsquare : (1 / 2 : ℝ) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (t / 2)]
    nlinarith [abs_nonneg (t / 2)]
  have herror : 5 / (t / 2) ^ 2 ≤ 20 := by
    apply (div_le_iff₀ (by linarith : 0 < (t / 2) ^ 2)).2
    linarith
  have hlog : Real.log |t / 2| ≤ Real.log (1 + |t|) := by
    apply Real.log_le_log (by linarith)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hz : ((a : ℂ) + (t : ℂ) * I) / 2 =
      ((a / 2 : ℝ) : ℂ) + I * ((t / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Zeta23.WeilEF.logDeriv_Gammaℝ ha, hz]
  simp only [Complex.add_re, Complex.div_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re]
  norm_num
  have hψupper := (abs_le.mp hψ).2
  push_cast at hψupper
  linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)]

private theorem gamma_ratio_large (e t : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1 / 4)
    (ht : 1 ≤ |t|) :
    ‖Gammaℝ (((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 5 * (1 + |t|) ^ e *
        ‖Gammaℝ (((1 / 2 - e : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  let f (u : ℝ) := Real.log ‖Gammaℝ ((u : ℂ) + (t : ℂ) * I)‖
  have hd (u : ℝ) (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
      HasDerivAt f (logDeriv Gammaℝ ((u : ℂ) + (t : ℂ) * I)).re u :=
    gammaOnLine_hasDerivAt_log_norm t u (by linarith [hu.1])
  have hstart : 1 / 2 - e ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨by linarith, by linarith⟩
  have hfin : 1 / 2 + e ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨by linarith, by linarith⟩
  have hDelta := (convex_Icc (1 / 4 : ℝ) (3 / 4)).image_sub_le_mul_sub_of_deriv_le
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hd u (interior_subset hu)).deriv]
      exact logDeriv_Gammaℝ_re_upper t u ht (interior_subset hu).1 (interior_subset hu).2)
    _ hstart _ hfin (by linarith)
  have hlog : f (1 / 2 + e) ≤ 5 + Real.log (1 + |t|) * e + f (1 / 2 - e) := by
    nlinarith
  have hpos (u : ℝ) (hu : 0 < u) : 0 < ‖Gammaℝ ((u : ℂ) + (t : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos (by simpa using hu))
  have h := Real.exp_le_exp.mpr hlog
  dsimp only [f] at h
  rw [Real.exp_add, Real.exp_add, Real.exp_log (hpos _ (by linarith)),
    Real.exp_log (hpos _ (by linarith)), ← Real.rpow_def_of_pos (by positivity)] at h
  exact h

private def shifted (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I

private theorem gamma_ratio_small :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ e t : ℝ, 0 ≤ e → e ≤ 1 / 4 → |t| ≤ 1 →
      ‖Gammaℝ (shifted (1 / 2 + e) t)‖ ≤ K * ‖Gammaℝ (shifted (1 / 2 - e) t)‖ := by
  let domain := Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 1
  let ratio (p : ℝ × ℝ) :=
    ‖Gammaℝ (shifted (1 / 2 + p.1) p.2)‖ / ‖Gammaℝ (shifted (1 / 2 - p.1) p.2)‖
  have hden (p : ℝ × ℝ) (hp : p ∈ domain) : 0 < ‖Gammaℝ (shifted (1 / 2 - p.1) p.2)‖ :=
    norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos (by
      simp [shifted]
      linarith [hp.1.2]))
  have hcompact : IsCompact domain := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn ratio domain := by
    intro p hp
    have hplus : Continuous (fun q : ℝ × ℝ => shifted (1 / 2 + q.1) q.2) := by
      unfold shifted
      fun_prop
    have hminus : Continuous (fun q : ℝ × ℝ => shifted (1 / 2 - q.1) q.2) := by
      unfold shifted
      fun_prop
    have hGplus := (Zeta23.WeilEF.differentiableAt_Gammaℝ
      (s := shifted (1 / 2 + p.1) p.2) (by simp [shifted]; linarith [hp.1.1])).continuousAt
    have hGminus := (Zeta23.WeilEF.differentiableAt_Gammaℝ
      (s := shifted (1 / 2 - p.1) p.2) (by simp [shifted]; linarith [hp.1.2])).continuousAt
    have hplus' := hGplus.comp (x := p) hplus.continuousAt
    have hminus' := hGminus.comp (x := p) hminus.continuousAt
    exact (hplus'.norm.div hminus'.norm (hden p hp).ne').continuousWithinAt
  obtain ⟨K, hK⟩ := hcompact.bddAbove_image hcont
  refine ⟨max 1 K, le_max_left _ _, fun e t he₀ he₁ ht => ?_⟩
  have hmem : (e, t) ∈ domain := ⟨⟨he₀, he₁⟩, abs_le.mp ht⟩
  exact (div_le_iff₀ (hden (e, t) hmem)).mp
    ((hK (Set.mem_image_of_mem ratio hmem)).trans (le_max_right _ _))

/-- The reflected zeta values satisfy a uniform product bound through the critical line. -/
theorem zeta_reflection_norm_le :
    ∃ K : ℝ, 0 < K ∧ ∀ e t : ℝ, 0 ≤ e → e ≤ 1 / 4 →
      ‖riemannZeta (((1 / 2 - e : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        K * (1 + |t|) ^ e * ‖riemannZeta (((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨B, hB, hsmall⟩ := gamma_ratio_small
  refine ⟨max B (Real.exp 5), lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _), ?_⟩
  intro e t he₀ he₁
  let s := shifted (1 / 2 - e) t
  let r := shifted (1 / 2 + e) t
  have hs : 0 < s.re := by simp [s, shifted]; linarith
  have hr : 0 < r.re := by simp [r, shifted]; linarith
  have hr1 : r ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp [r, shifted] at this
    linarith
  have hreflect : 1 - s = conj r := by
    apply Complex.ext <;> simp [s, r, shifted] <;> ring
  have hGamma : ‖Gammaℝ r‖ ≤ max B (Real.exp 5) * (1 + |t|) ^ e * ‖Gammaℝ s‖ := by
    rcases le_or_gt 1 |t| with ht | ht
    · exact (gamma_ratio_large e t he₀ he₁ ht).trans
        (by dsimp [r, s, shifted]; gcongr; exact le_max_right _ _)
    · have hpow : 1 ≤ (1 + |t|) ^ e := Real.one_le_rpow (by linarith [abs_nonneg t]) he₀
      have hcoef : B ≤ max B (Real.exp 5) * (1 + |t|) ^ e := by
        calc
          B = B * 1 := (mul_one B).symm
          _ ≤ max B (Real.exp 5) * (1 + |t|) ^ e := by gcongr; exact le_max_left _ _
      exact (hsmall e t he₀ he₁ ht.le).trans
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  have hprod (z : ℂ) (hz : 0 < z.re) :
      riemannZeta z * Gammaℝ z = completedRiemannZeta z := by
    have hne : z ≠ 0 := fun h => by simp [h] at hz
    rw [riemannZeta_def_of_ne_zero hne, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hz)]
  have hsym : ‖riemannZeta s‖ * ‖Gammaℝ s‖ = ‖riemannZeta r‖ * ‖Gammaℝ r‖ := by
    rw [← norm_mul, ← norm_mul, hprod s hs, ← completedRiemannZeta_one_sub s, hreflect,
      ← hprod (conj r) (by simpa using hr), Zeta23.riemannZeta_conj hr1, Gammaℝ_conj,
      ← map_mul, Complex.norm_conj, hprod r hr]
  have hpos := norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos hs)
  change ‖riemannZeta s‖ ≤ max B (Real.exp 5) * (1 + |t|) ^ e * ‖riemannZeta r‖
  apply le_of_mul_le_mul_right _ hpos
  rw [hsym]
  calc
    _ ≤ ‖riemannZeta r‖ * (max B (Real.exp 5) * (1 + |t|) ^ e * ‖Gammaℝ s‖) :=
      mul_le_mul_of_nonneg_left hGamma (norm_nonneg _)
    _ = _ := by ring

end D5.S3.Weil.Analytic.NymanZetaReflectionBound
