/- GID: D5/S3/Weil/Analytic/NymanCompletionFactorError
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanCompletionFactorError
   mirror-E: none(waiver:unbounded-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform L2 error for the Nyman completion factor along horizontal shifts. -/

import D5.S3.Weil.Mertens.Cryptids.DigammaBinet.Foundation
import D5.S3.Weil.ZetaExplicit.XiLogDeriv
import D5.S3.Weil.ZetaExplicit.GammaRBracket
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Analytic.NymanCompletionFactorError

open Complex

private theorem gamma_log_bound (s : ℂ) (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 3 / 4) :
    ‖logDeriv Complex.Gammaℝ s‖ ≤ 12 + Real.log (2 + |s.im|) / 2 := by
  let w : ℂ := s / 2
  let R : ℝ := 2 + |s.im|
  have hs : 0 < s.re := by linarith
  have hwre : w.re = s.re / 2 := by simp [w]
  have hwim : w.im = s.im / 2 := by simp [w]
  have hwmin : 1 / 8 ≤ w.re := by rw [hwre]; linarith
  have hwpos : 0 < w.re := by linarith
  have hwmax : w.re ≤ 3 / 8 := by rw [hwre]; linarith
  have hnmin : 1 / 8 ≤ ‖w‖ := hwmin.trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hnpos : 0 < ‖w‖ := by linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg s.im]
  have hnmax : ‖w‖ ≤ R := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_pos hwpos, hwim, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [R]
    linarith [abs_nonneg s.im]
  have hloglower : -(7 : ℝ) ≤ Real.log ‖w‖ := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 8) hnmin
    rw [one_div, Real.log_inv] at h
    have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
    linarith
  have hlogupper : Real.log ‖w‖ ≤ Real.log R := Real.log_le_log hnpos hnmax
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlognorm : ‖Complex.log w‖ ≤ Real.log R + 11 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    have habs : |Real.log ‖w‖| ≤ Real.log R + 7 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.abs_arg_le_pi w, Real.pi_lt_four]
  have hBinet :=
    ConjectureMachines.Semantics.Riemann.DigammaBinet.norm_digamma_sub_log_le_norm_add_re hwpos
  have hInvA : 1 / (2 * ‖w‖) ≤ 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hInvB : 1 / (2 * w.re) ≤ 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hpsi : ‖Complex.digamma w‖ ≤ Real.log R + 19 := by
    have hsum : Complex.digamma w =
        (Complex.digamma w - Complex.log w) + Complex.log w := by abel
    have htri : ‖Complex.digamma w‖ ≤ ‖Complex.digamma w - Complex.log w‖ +
        ‖Complex.log w‖ := by
      nth_rw 1 [hsum]
      exact norm_add_le _ _
    linarith
  have hlogpi : |Real.log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_lt_four]
  rw [Zeta23.WeilEF.logDeriv_Gammaℝ hs]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat, norm_mul, norm_one]
  change |Real.log Real.pi| / 2 + 1 / 2 * ‖Complex.digamma w‖ ≤ _
  change ‖Complex.digamma w‖ ≤ Real.log (2 + |s.im|) + 19 at hpsi
  linarith

private theorem gronwall_deviation {L a b : ℝ} (hL : 0 < L) (hab : a ≤ b) {F F' : ℝ → ℂ}
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) (ha : F a = 1)
    (hd : ∀ x ∈ Set.Icc a b, ‖F' x‖ ≤ L * ‖F x‖) :
    ‖F b - 1‖ ≤ Real.exp (L * (b - a)) - 1 := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun x => F x - 1) (f' := F') (δ := 0) (K := L) (ε := L)
    (a := a) (b := b)
    (fun x hx => ((hF x hx).sub_const 1).continuousAt.continuousWithinAt)
    (fun x hx => ((hF x ⟨hx.1, hx.2.le⟩).sub_const 1).hasDerivWithinAt)
    (by simp [ha])
    (fun x hx => by
      have htriangle : ‖F x‖ ≤ ‖F x - 1‖ + 1 := by
        have hf : F x = (F x - 1) + 1 := by abel
        nth_rw 1 [hf]
        simpa only [norm_one] using (norm_add_le (F x - 1) (1 : ℂ))
      calc
        ‖F' x‖ ≤ L * ‖F x‖ := hd x ⟨hx.1, hx.2.le⟩
        _ ≤ L * (‖F x - 1‖ + 1) := mul_le_mul_of_nonneg_left htriangle hL.le
        _ = L * ‖F x - 1‖ + L := by ring)
    b ⟨hab, le_rfl⟩
  simpa [gronwallBound_of_K_ne_0 hL.ne', hL.ne'] using h


private def completionA (s : ℂ) : ℂ := s * (s - 1) * Complex.Gammaℝ s * (1 / 2)

private theorem completionA_nonzero {s : ℂ} (hlo : 0 < s.re) (hhi : s.re < 1) :
    completionA s ≠ 0 := by
  have hs : s ≠ 0 := by intro h; simp [h] at hlo
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 := sub_eq_zero.mp h
    simp [h1] at hhi
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs1) (Gammaℝ_ne_zero_of_re_pos hlo))
    (by norm_num)

private theorem completionA_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ completionA s := by
  unfold completionA
  exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
    (Zeta23.WeilEF.differentiableAt_Gammaℝ hs)).mul_const _

private theorem completionA_log_bound (s : ℂ) (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 3 / 4) :
    ‖logDeriv completionA s‖ ≤ 20 + Real.log (2 + |s.im|) / 2 := by
  have hs : 0 < s.re := by linarith
  have hs0 : 1 / 4 ≤ ‖s‖ := hlo.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hs1 : 1 / 4 ≤ ‖s - 1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (s - 1))
    rw [Complex.sub_re, Complex.one_re, abs_of_nonpos (by linarith)]
    linarith
  have hns : 0 < ‖s‖ := by linarith
  have hns1 : 0 < ‖s - 1‖ := by linarith
  have hs_ne := norm_pos_iff.mp hns
  have hs1_ne := norm_pos_iff.mp hns1
  have hg := Gammaℝ_ne_zero_of_re_pos hs
  have hdg := Zeta23.WeilEF.differentiableAt_Gammaℝ hs
  have hds : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hlog : logDeriv completionA s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s := by
    unfold completionA
    rw [logDeriv_mul_const _ _ (by norm_num), logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1)) (g := Gammaℝ) _
      (mul_ne_zero hs_ne hs1_ne) hg
      (differentiableAt_id.mul hds) hdg,
      logDeriv_fun_mul (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) _ hs_ne hs1_ne differentiableAt_id hds]
    simp [logDeriv_apply]
  have hinv : ‖(1 : ℂ) / s‖ ≤ 4 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ hns).2 (by linarith)
  have hinv1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 4 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ hns1).2 (by linarith)
  rw [hlog]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le ((1 : ℂ) / s) (1 / (s - 1)), gamma_log_bound s hlo hhi]

private def horizontalPoint (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

private theorem completionA_horizontal (a b t : ℝ) (ha : 1 / 4 ≤ a) (hb : b ≤ 3 / 4) (hab : a ≤ b) :
    ‖completionA (horizontalPoint b t) / completionA (horizontalPoint a t) - 1‖ ≤
      Real.exp ((20 + Real.log (2 + |t|) / 2) * (b - a)) - 1 := by
  let L : ℝ := 20 + Real.log (2 + |t|) / 2
  let F : ℝ → ℂ := fun x => completionA (horizontalPoint x t) / completionA (horizontalPoint a t)
  let F' : ℝ → ℂ := fun x => deriv completionA (horizontalPoint x t) /
    completionA (horizontalPoint a t)
  have ha0 : completionA (horizontalPoint a t) ≠ 0 :=
    completionA_nonzero (by simp [horizontalPoint]; linarith)
      (by simp [horizontalPoint]; linarith)
  have hL : 0 < L := by
    dsimp [L]
    linarith [Real.log_nonneg (by linarith [abs_nonneg t] : 1 ≤ 2 + |t|)]
  refine gronwall_deviation (F := F) (F' := F') hL hab ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 < (horizontalPoint x t).re := by simp [horizontalPoint]; linarith [hx.1]
    have hA := (completionA_differentiableAt hx0).hasDerivAt
    have hf : HasDerivAt (fun z : ℂ => completionA (z + (t : ℂ) * I))
        (deriv completionA (horizontalPoint x t)) (x : ℂ) := by
      exact hA.comp_add_const (x : ℂ) ((t : ℂ) * I)
    exact (hf.comp_ofReal).div_const _
  · exact div_self ha0
  · intro x hx
    have hxs : 1 / 4 ≤ (horizontalPoint x t).re := by simpa [horizontalPoint] using ha.trans hx.1
    have hxt : (horizontalPoint x t).re ≤ 3 / 4 := by simpa [horizontalPoint] using hx.2.trans hb
    have hxn := completionA_nonzero (by linarith : 0 < (horizontalPoint x t).re)
      (by linarith : (horizontalPoint x t).re < 1)
    have hd : F' x = logDeriv completionA (horizontalPoint x t) * F x := by
      dsimp [F, F']
      rw [logDeriv_apply]
      field_simp
    rw [hd, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [horizontalPoint, L] using completionA_log_bound (horizontalPoint x t) hxs hxt


private theorem exp_sub_one_le_mul (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
  nlinarith

private theorem exponential_shift_bound (R ε : ℝ) (hR : 1 ≤ R)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / 8) :
    Real.exp ((20 + Real.log R / 2) * (2 * ε)) - 1 ≤
      (48 * Real.exp 5) * ε * R ^ (1 / 4 : ℝ) := by
  let x := (20 + Real.log R / 2) * (2 * ε)
  have hRp : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hrpow : 1 ≤ R ^ (1 / 8 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hl := Real.log_le_rpow_div hRp.le (by norm_num : (0 : ℝ) < 1 / 8)
  have hx_bound : x ≤ 48 * ε * R ^ (1 / 8 : ℝ) := by
    have hl' : 40 + Real.log R ≤ 48 * R ^ (1 / 8 : ℝ) := by linarith
    dsimp [x]
    nlinarith [mul_le_mul_of_nonneg_right hl' he₀]
  have hx_exp : Real.exp x ≤ Real.exp 5 * R ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos hRp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [x]
    nlinarith [mul_le_mul_of_nonneg_left he₁ hlog]
  have hx_max_nonneg : 0 ≤ 48 * ε * R ^ (1 / 8 : ℝ) := by positivity
  calc
    Real.exp x - 1 ≤ x * Real.exp x := exp_sub_one_le_mul x
    _ ≤ (48 * ε * R ^ (1 / 8 : ℝ)) * (Real.exp 5 * R ^ (1 / 8 : ℝ)) :=
      mul_le_mul hx_bound hx_exp (Real.exp_nonneg _) hx_max_nonneg
    _ = (48 * Real.exp 5) * ε * R ^ (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, Real.rpow_add hRp]
      ring


/-- The completion ratio error divided by the critical-line Mellin variable. -/
def correction (ε k t : ℝ) : ℂ :=
  let s₀ := horizontalPoint (1 / 2) t
  let sLow := horizontalPoint (1 / 2 - (1 - k) * ε) t
  let sHigh := horizontalPoint (1 / 2 + (1 + k) * ε) t
  (completionA sHigh / completionA sLow * (s₀ / sLow) - 1) / s₀

private theorem correction_majorant (ε k t : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1 / 8)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ‖correction ε k t‖ ≤ (5 * (96 * Real.exp 5 + 4)) * ε * (2 + |t|) ^ (-3 / 4 : ℝ) := by
  let a := 1 / 2 - (1 - k) * ε
  let b := 1 / 2 + (1 + k) * ε
  let R := 2 + |t|
  let s₀ := horizontalPoint (1 / 2) t
  let sLow := horizontalPoint a t
  let sHigh := horizontalPoint b t
  let r := completionA sHigh / completionA sLow
  let v := s₀ / sLow
  have hd : b - a = 2 * ε := by dsimp [a, b]; ring
  have ha : 1 / 4 ≤ a := by dsimp [a]; nlinarith [mul_nonneg hk0 he0]
  have hb : b ≤ 3 / 4 := by dsimp [b]; nlinarith [mul_nonneg (sub_nonneg.mpr hk1) he0]
  have hab : a ≤ b := by linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg t]
  have hRp : 0 < R := by linarith
  have hr : ‖r - 1‖ ≤ (48 * Real.exp 5) * ε * R ^ (1 / 4 : ℝ) := by
    have h := completionA_horizontal a b t ha hb hab
    rw [hd] at h
    exact h.trans (exponential_shift_bound R ε hR he0 he1)
  have hsLowRe : sLow.re = a := by simp [sLow, horizontalPoint]
  have hsLowNorm : 1 / 4 ≤ ‖sLow‖ := by
    have h := (le_abs_self sLow.re).trans (Complex.abs_re_le_norm sLow)
    rw [hsLowRe] at h
    exact ha.trans h
  have hsLowPos : 0 < ‖sLow‖ := by linarith
  have hsLowNe := norm_pos_iff.mp hsLowPos
  have hs_sub : s₀ - sLow = (((1 - k) * ε : ℝ) : ℂ) := by
    push_cast
    dsimp [s₀, sLow, a, horizontalPoint]
    push_cast
    ring
  have hv_dev : ‖v - 1‖ ≤ 4 * ε := by
    have h := show v - 1 = (s₀ - sLow) / sLow by
      dsimp [v]
      field_simp
    rw [h, hs_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr hk1) he0)]
    apply (div_le_iff₀ hsLowPos).2
    nlinarith [mul_le_mul_of_nonneg_left hsLowNorm (show 0 ≤ 4 * ε by positivity),
      mul_nonneg hk0 he0]
  have hv : ‖v‖ ≤ 2 := by
    have h := norm_add_le (v - 1) (1 : ℂ)
    rw [norm_one, sub_add_cancel] at h
    linarith
  have hrpow : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hq : ‖r * v - 1‖ ≤ (96 * Real.exp 5 + 4) * ε * R ^ (1 / 4 : ℝ) := by
    rw [show r * v - 1 = (r - 1) * v + (v - 1) by ring]
    calc
      _ ≤ ‖(r - 1) * v‖ + ‖v - 1‖ := norm_add_le _ _
      _ ≤ ((48 * Real.exp 5) * ε * R ^ (1 / 4 : ℝ)) * 2 + 4 * ε := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hr hv (norm_nonneg _) (by positivity)) hv_dev
      _ ≤ (96 * Real.exp 5 + 4) * ε * R ^ (1 / 4 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hrpow (show 0 ≤ 4 * ε by positivity)]
  have hhalf : 1 / 2 ≤ ‖s₀‖ := by
    simpa [s₀, horizontalPoint, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      using Complex.abs_re_le_norm s₀
  have him : |t| ≤ ‖s₀‖ := by
    simpa [s₀, horizontalPoint] using Complex.abs_im_le_norm s₀
  have hs₀ : R ≤ 5 * ‖s₀‖ := by dsimp [R]; linarith
  have hs₀p : 0 < ‖s₀‖ := by linarith
  change ‖(r * v - 1) / s₀‖ ≤ _
  rw [norm_div]
  calc
    _ ≤ ((96 * Real.exp 5 + 4) * ε * R ^ (1 / 4 : ℝ)) / (R / 5) := by
      exact div_le_div_of_nonneg_right hq hs₀p.le |>.trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    _ = (5 * (96 * Real.exp 5 + 4)) * ε * (2 + |t|) ^ (-3 / 4 : ℝ) := by
      change _ = _ * _ * R ^ (-3 / 4 : ℝ)
      rw [show (-3 / 4 : ℝ) = 1 / 4 + (-1) by norm_num, Real.rpow_add hRp,
        Real.rpow_neg_one]
      field_simp [hRp.ne']


open MeasureTheory

/-- The angular-frequency Mellin measure (dt/(2π)). -/
def mellinMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume

private theorem correction_continuous (ε k : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1 / 8)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : Continuous (correction ε k) := by
  let a := 1 / 2 - (1 - k) * ε
  let b := 1 / 2 + (1 + k) * ε
  have ha : 1 / 4 ≤ a := by dsimp [a]; nlinarith [mul_nonneg hk0 he0]
  have ha' : a ≤ 1 / 2 := by
    dsimp [a]
    linarith [mul_nonneg (sub_nonneg.mpr hk1) he0]
  have hb : 0 < b := by dsimp [b]; nlinarith [mul_nonneg hk0 he0]
  have hp (x : ℝ) : Continuous (horizontalPoint x) := by unfold horizontalPoint; fun_prop
  have hA (x : ℝ) (hx : 0 < x) :
      Continuous (fun t => completionA (horizontalPoint x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hreal : 0 < (horizontalPoint x t).re := by simpa [horizontalPoint] using hx
    exact (completionA_differentiableAt hreal).continuousAt.comp (hp x).continuousAt
  have hAn (t : ℝ) : completionA (horizontalPoint a t) ≠ 0 :=
    completionA_nonzero (by simp [horizontalPoint]; linarith)
      (by simp [horizontalPoint]; linarith)
  have hpn (x : ℝ) (hx : 0 < x) (t : ℝ) : horizontalPoint x t ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [horizontalPoint] at hre
    linarith
  change Continuous (fun t => (completionA (horizontalPoint b t) /
    completionA (horizontalPoint a t) * (horizontalPoint (1 / 2) t / horizontalPoint a t) - 1) /
      horizontalPoint (1 / 2) t)
  exact ((((hA b hb).div (hA a (by linarith)) hAn).mul
    ((hp (1 / 2)).div (hp a) (hpn a (by linarith)))).sub continuous_const).div
      (hp (1 / 2)) (hpn (1 / 2) (by norm_num))

/-- One constant bounds the normalized completion error in (L^2) for all admissible
damping parameters and continuous weights. -/
theorem uniform_completion_factor_mellin_error : ∃ K : ℝ, 0 < K ∧ ∀ ε k : ℝ,
    0 ≤ ε → ε ≤ 1 / 8 → 0 ≤ k → k ≤ 1 →
      MemLp (correction ε k) 2 mellinMeasure ∧
      Real.sqrt (∫ t, ‖correction ε k t‖ ^ 2 ∂mellinMeasure) ≤ K * ε := by
  let C : ℝ := 5 * (96 * Real.exp 5 + 4)
  let G (t : ℝ) : ℝ := (1 + ‖t‖) ^ (-3 / 2 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hG₀ (t : ℝ) : 0 ≤ G t := by dsimp [G]; positivity
  have hG : Integrable G mellinMeasure := by
    have h : Integrable G (volume : Measure ℝ) := by
      simpa only [G, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by ring] using
        (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3 / 2 : ℝ)) (by norm_num))
    exact h.smul_measure ENNReal.ofReal_ne_top
  let J : ℝ := ∫ t, G t ∂mellinMeasure
  have hJ : 0 ≤ J := integral_nonneg hG₀
  refine ⟨C * (Real.sqrt J + 1), by positivity, ?_⟩
  intro ε k he0 he1 hk0 hk1
  have hf := (correction_continuous ε k he0 he1 hk0 hk1).aestronglyMeasurable (μ := mellinMeasure)
  have hS (t : ℝ) : ‖correction ε k t‖ ^ 2 ≤ (C * ε) ^ 2 * G t := by
    have hR : 0 < 2 + |t| := by linarith [abs_nonneg t]
    have hr : ((2 + |t|) ^ (-3 / 4 : ℝ)) ^ 2 = (2 + |t|) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 1
      norm_num
    have hP : (2 + |t|) ^ (-3 / 2 : ℝ) ≤ G t := by
      dsimp [G]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hM := pow_le_pow_left₀ (norm_nonneg _) (correction_majorant ε k t he0 he1 hk0 hk1) 2
    change ‖correction ε k t‖ ^ 2 ≤ (C * ε * (2 + |t|) ^ (-3 / 4 : ℝ)) ^ 2 at hM
    rw [mul_pow, hr] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left hP (sq_nonneg _))
  have hGI : Integrable (fun t => (C * ε) ^ 2 * G t) mellinMeasure := hG.const_mul _
  have hSq : Integrable (fun t => ‖correction ε k t‖ ^ 2) mellinMeasure :=
    hGI.mono' (hf.norm.pow 2) (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hS t)
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).2 hSq, ?_⟩
  have hint : (∫ t, ‖correction ε k t‖ ^ 2 ∂mellinMeasure) ≤ (C * ε) ^ 2 * J := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => sq_nonneg _) hGI
      (Filter.Eventually.of_forall hS)
  calc
    _ ≤ Real.sqrt ((C * ε) ^ 2 * J) := Real.sqrt_le_sqrt hint
    _ = (C * ε) * Real.sqrt J := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ C * (Real.sqrt J + 1) * ε := by nlinarith [mul_nonneg hC.le he0]



#print axioms uniform_completion_factor_mellin_error

end D5.S3.Weil.Analytic.NymanCompletionFactorError
