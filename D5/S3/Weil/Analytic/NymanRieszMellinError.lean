/- GID: D5/S3/Weil/Analytic/NymanRieszMellinError
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanRieszMellinError
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The fixed-damping Riesz cutoff has an integrable squared Mellin error. -/

import D5.S3.Weil.Analytic.NymanDampedMobiusRiesz
import D5.S3.Weil.Analytic.NymanZetaReflectionBound
import D5.S3.Weil.ZetaPntBounds.MobiusBoundaryClusterExclusion

/-! Squared Mellin error of the first-order Riesz-weighted Möbius sum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex MeasureTheory
open D5.S3.Weil.ZetaPntBounds.MobiusBoundaryClusterExclusion
  (norm_riemannZeta_le_rpow_on_boundary_disks)

namespace D5.S3.Weil.Analytic.NymanRieszMellinError

private def linePoint (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

private theorem continuous_linePoint (σ : ℝ) : Continuous (linePoint σ) := by
  unfold linePoint
  fun_prop

private theorem linePoint_ne_one {σ : ℝ} (hσ : σ < 1) (t : ℝ) : linePoint σ t ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  simp [linePoint] at hr
  linarith

private theorem norm_zeta_right_line
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {σ a : ℝ} (hσ₀ : 1 / 2 < σ) (hσ₁ : σ < 1) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta (linePoint σ t)‖ ≤ C * (1 + |t|) ^ a := by
  obtain ⟨r, C, T, hr, hC, _, hlarge⟩ :=
    norm_riemannZeta_le_rpow_on_boundary_disks hσ₀ hσ₁ ha
      (fun z hz hz1 => hzero z (hσ₀.trans hz) hz1)
  have hcont : Continuous (fun t : ℝ => ‖riemannZeta (linePoint σ t)‖) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ((differentiableAt_riemannZeta (linePoint_ne_one hσ₁ t)).continuousAt.comp
      (continuous_linePoint σ).continuousAt).norm
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -T) (b := T)).bddAbove_image hcont.continuousOn
  refine ⟨max C M, hC.trans_le (le_max_left _ _), fun t => ?_⟩
  have hp : 1 ≤ (1 + |t|) ^ a :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) ha.le
  by_cases ht : T ≤ |t|
  · have h := hlarge t ht (linePoint σ t) (Metric.mem_closedBall_self hr.le)
    exact h.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (abs_nonneg t) (by linarith) ha.le)
      (Real.rpow_nonneg (abs_nonneg t) _) (hC.le.trans (le_max_left _ _)))
  · have hm : ‖riemannZeta (linePoint σ t)‖ ≤ M :=
      hM (Set.mem_image_of_mem _ (abs_le.mp (lt_of_not_ge ht).le))
    exact hm.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (hC.le.trans (le_max_left _ _)) hp))

private theorem norm_left_multiplier
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {e : ℝ} (he : 0 < e) (hemax : e ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta (linePoint (1 / 2 - e) t) / linePoint (1 / 2 - e) t‖ ≤
        C * (1 + |t|) ^ (e - 15 / 16) := by
  obtain ⟨A, hA, hright⟩ := norm_zeta_right_line hzero
    (σ := 1 / 2 + e) (a := 1 / 16) (by linarith) (by linarith) (by norm_num)
  obtain ⟨B, hB, hreflect⟩ :=
    D5.S3.Weil.Analytic.NymanZetaReflectionBound.zeta_reflection_norm_le
  refine ⟨5 * (B * A), by positivity, fun t => ?_⟩
  let H := 1 + |t|
  have hH : 0 < H := by dsimp [H]; positivity
  let s := linePoint (1 / 2 - e) t
  have hsRe : 1 / 4 ≤ ‖s‖ := by
    have hr := Complex.abs_re_le_norm s
    have hRe : s.re = 1 / 2 - e := by simp [s, linePoint]
    rw [hRe, abs_of_pos (by linarith)] at hr
    linarith
  have hsIm : |t| ≤ ‖s‖ := by simpa [s, linePoint] using Complex.abs_im_le_norm s
  have hs : H ≤ 5 * ‖s‖ := by dsimp [H]; linarith
  have hz := (hreflect e t he.le hemax).trans
    (mul_le_mul_of_nonneg_left (hright t) (mul_nonneg hB.le (Real.rpow_nonneg hH.le e)))
  change ‖riemannZeta s‖ ≤ B * H ^ e * (A * H ^ (1 / 16 : ℝ)) at hz
  rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖s‖)]
  calc
    ‖riemannZeta s‖ ≤ B * H ^ e * (A * H ^ (1 / 16 : ℝ)) := hz
    _ = B * A * H ^ (e + 1 / 16) := by rw [Real.rpow_add hH]; ring
    _ = B * A * H ^ (e - 15 / 16) * H := by
      rw [show e + 1 / 16 = (e - 15 / 16) + 1 by ring, Real.rpow_add hH, Real.rpow_one]
      ring
    _ ≤ B * A * H ^ (e - 15 / 16) * (5 * ‖s‖) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg hB.le hA.le) (Real.rpow_nonneg hH.le _))
    _ = 5 * (B * A) * H ^ (e - 15 / 16) * ‖s‖ := by ring


private theorem weighted_square_estimate
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {e b C : ℝ} (he : 0 < e) (hemax : e ≤ 1 / 4) (hC : 0 < C)
    (F : ℝ → ℝ → ℂ)
    (hF : ∀ X : ℝ, 1 ≤ X → Continuous (F X))
    (hcut : ∀ X t : ℝ, 1 ≤ X → ‖F X t‖ ≤ C * X ^ (-b) * (1 + |t|) ^ (1 / 16 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      let sq := fun t : ℝ =>
        ‖(riemannZeta (linePoint (1 / 2 - e) t) / linePoint (1 / 2 - e) t) * F X t‖ ^ 2
      Integrable sq ∧ (∫ t : ℝ, sq t) ≤ K * X ^ (-2 * b) := by
  obtain ⟨A, hA, hmul⟩ := norm_left_multiplier hzero he hemax
  let w := fun t : ℝ => (1 + |t|) ^ (-5 / 4 : ℝ)
  have hw : Integrable w := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 5 / 4 := by norm_num
    simpa only [w, Real.norm_eq_abs, neg_div] using
      (integrable_one_add_norm hdim : Integrable fun t : ℝ => (1 + ‖t‖) ^ (-(5 / 4 : ℝ)))
  refine ⟨max 1 ((A * C) ^ 2 * ∫ t : ℝ, w t),
    zero_lt_one.trans_le (le_max_left _ _), fun X hX => ?_⟩
  dsimp only
  let sq := fun t : ℝ =>
    ‖(riemannZeta (linePoint (1 / 2 - e) t) / linePoint (1 / 2 - e) t) * F X t‖ ^ 2
  change Integrable sq ∧ (∫ t : ℝ, sq t) ≤ _
  have hX' : 0 < X := zero_lt_one.trans_le hX
  have hcont : Continuous sq := by
    have hline := continuous_linePoint (1 / 2 - e)
    have hzeta : Continuous (fun t => riemannZeta (linePoint (1 / 2 - e) t)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (differentiableAt_riemannZeta (linePoint_ne_one (by linarith) t)).continuousAt.comp
        hline.continuousAt
    have hne (t : ℝ) : linePoint (1 / 2 - e) t ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp [linePoint] at hr
      linarith
    exact (((hzeta.div hline hne).mul (hF X hX)).norm).pow 2
  have hbound (t : ℝ) : sq t ≤ ((A * C) ^ 2 * X ^ (-2 * b)) * w t := by
    let H := 1 + |t|
    have hH : 1 ≤ H := by dsimp [H]; linarith [abs_nonneg t]
    have hH' : 0 < H := zero_lt_one.trans_le hH
    have hpoint :
        ‖(riemannZeta (linePoint (1 / 2 - e) t) / linePoint (1 / 2 - e) t) * F X t‖ ≤
          (A * C) * X ^ (-b) * H ^ (-5 / 8 : ℝ) := by
      rw [norm_mul]
      calc
        _ ≤ (A * H ^ (e - 15 / 16)) * (C * X ^ (-b) * H ^ (1 / 16 : ℝ)) := by
          exact mul_le_mul (hmul t) (hcut X t hX) (norm_nonneg _)
            (mul_nonneg hA.le (Real.rpow_nonneg hH'.le _))
        _ = (A * C) * X ^ (-b) * H ^ (e - 7 / 8) := by
          rw [show e - 7 / 8 = (e - 15 / 16) + 1 / 16 by ring, Real.rpow_add hH']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
          (mul_nonneg (mul_nonneg hA.le hC.le) (Real.rpow_nonneg hX'.le _))
    change _ ^ 2 ≤ _
    calc
      _ ≤ ((A * C) * X ^ (-b) * H ^ (-5 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
      _ = ((A * C) ^ 2 * X ^ (-2 * b)) * w t := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hX'.le, ← Real.rpow_mul_natCast hH'.le]
        change (A * C) ^ 2 * X ^ ((-b) * 2) * H ^ ((-5 / 8 : ℝ) * 2) =
          (A * C) ^ 2 * X ^ (-2 * b) * H ^ (-5 / 4 : ℝ)
        rw [show (-b) * 2 = -2 * b by ring, show (-5 / 8 : ℝ) * 2 = -5 / 4 by norm_num]
  have hdom : Integrable (fun t => ((A * C) ^ 2 * X ^ (-2 * b)) * w t) :=
    hw.const_mul _
  have hsqNonneg (t : ℝ) : 0 ≤ sq t := sq_nonneg _
  have hsq : Integrable sq := hdom.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by simpa [abs_of_nonneg (hsqNonneg t)] using hbound t)
  refine ⟨hsq, (integral_mono hsq hdom hbound).trans ?_⟩
  rw [integral_const_mul]
  calc
    _ = ((A * C) ^ 2 * ∫ t : ℝ, w t) * X ^ (-2 * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX'.le _)


open scoped ArithmeticFunction.Moebius

private noncomputable def rieszError (e X t : ℝ) : ℂ :=
  let s := linePoint (1 / 2 + e) t
  (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ s) *
    (1 - (n : ℂ) / (X : ℂ))) - (riemannZeta s)⁻¹

private theorem continuous_rieszError
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {e : ℝ} (he : 0 < e) (hemax : e ≤ 1 / 4) (X : ℝ) :
    Continuous (rieszError e X) := by
  have hpoint := continuous_linePoint (1 / 2 + e)
  have hne (t : ℝ) : linePoint (1 / 2 + e) t ≠ 1 :=
    linePoint_ne_one (by linarith) t
  have hzeta : Continuous (fun t => riemannZeta (linePoint (1 / 2 + e) t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (differentiableAt_riemannZeta (hne t)).continuousAt.comp hpoint.continuousAt
  have hinv := hzeta.inv₀ (fun t =>
    hzero (linePoint (1 / 2 + e) t) (by simpa [linePoint] using he) (hne t))
  apply Continuous.sub _ hinv
  apply continuous_finsetSum
  intro n hn
  have hnN : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnN.ne'
  have hpow := hpoint.const_cpow (b := (n : ℂ)) (Or.inl hnC)
  exact (continuous_const.div hpow
    (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))).mul continuous_const

/-- The fixed-damping Riesz Mellin error is square integrable with quantitative cutoff decay. -/
theorem riesz_mellin_error
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {e b : ℝ} (hemax : e ≤ 1 / 4) (hb : 0 < b) (hbe : b < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      let sq := fun t : ℝ =>
        let sMinus : ℂ := ((1 / 2 - e : ℝ) : ℂ) + (t : ℂ) * I
        let sPlus : ℂ := ((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I
        let cutoff := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ sPlus) *
          (1 - (n : ℂ) / (X : ℂ))
        ‖(riemannZeta sMinus / sMinus) * (cutoff - (riemannZeta sPlus)⁻¹)‖ ^ 2
      Integrable sq ∧ (∫ t : ℝ, sq t) ≤ K * X ^ (-2 * b) := by
  obtain ⟨C, hC, hcut⟩ :=
    D5.S3.Weil.Analytic.NymanDampedMobiusRiesz.weighted_mobius_error hzero
      (δ := 1 / 16) (by linarith) hb hbe (by norm_num)
  exact weighted_square_estimate hzero (hb.trans hbe) hemax hC (rieszError e)
    (fun X _ => continuous_rieszError hzero (hb.trans hbe) hemax X)
    (fun X t hX => hcut X t hX)


end D5.S3.Weil.Analytic.NymanRieszMellinError
