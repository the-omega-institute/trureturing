import D5.S3.Arith.Robin.CompleteMertensPeak
import D5.S3.Weil.Mertens.WeightedTailWindowMass

/-!
# Centered Robin variance on power windows

Source-only draft. The final theorem takes the pending both-sign theorem
`PrimeWindowPoleGrowth.off_line_zero_forces_complete_window_mass` as an explicit premise
with its exact proposed type. The estimates use the original coordinate and the finite
inverse identity with its signed endpoint defect.

Elaboration is unchecked. In particular, the restricted-measure Hölder
conversion and the eventual power-window pullback are written out for verification.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.RobinCenteredVariance

open Filter MeasureTheory Real Set
open scoped Topology
open D5.S3.Arith.Robin.CompleteMertensPeak (Q psiErrorKernel)
open D5.S3.Weil.Mertens.WeightedPrimeLimit (chebyshev_error_kernel_integrable)
open D5.S3.Weil.Mertens.WeightedTailTransport (tail transport weightedTail)
open D5.S3.Weil.Mertens.WeightedTailInverse (a a_pos inverse v v_le_inv v_nonneg)
open D5.S3.Weil.Mertens.WeightedTailWindowMass (endpointDefect)

/-- The normalized actual Robin signal in the original coordinate. -/
def robinSignal (x : ℝ) : ℝ :=
  -sqrt x * a x * weightedTail psiErrorKernel x

/-- The logarithmic mean on a finite window. -/
def robinMean (Y B : ℝ) : ℝ :=
  (∫ x in Y..B, robinSignal x / x) / log (B / Y)

/-- The unnormalized logarithmic squared error about a constant. -/
def varianceAbout (Y B c : ℝ) : ℝ :=
  ∫ x in Y..B, (robinSignal x - c) ^ 2 / x

/-- Centered Robin variance on the power window `[Y, Y^b]`. -/
def centeredVariance (Y b : ℝ) : ℝ :=
  varianceAbout Y (Y ^ b) (robinMean Y (Y ^ b))

private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by
  simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)

private lemma kernel_integrable {Y : ℝ} (hY : 1 ≤ Y) :
    IntegrableOn psiErrorKernel (Ioi Y) :=
  chebyshev_error_kernel_integrable.mono_set (Ioi_subset_Ioi hY)

private lemma robinSignal_continuousOn {Y B : ℝ} (hY : 2 ≤ Y) :
    ContinuousOn robinSignal (Icc Y B) := by
  have hw : ContinuousOn (weightedTail psiErrorKernel) (Icc Y B) :=
    (transport hY (kernel_integrable (by linarith))).1.continuousOn_Ici_primitive_Ioi.mono
      (fun _ ht => ht.1)
  have ha : ContinuousOn a (Icc Y B) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by linarith : (1 : ℝ) < Y) ht.1
    have hl := log_pos ht1
    have hc := continuousAt_log (zero_lt_one.trans ht1).ne'
    exact ((hc.pow 2).div (hc.const_add 1) (by positivity)).continuousWithinAt
  exact (continuous_sqrt.continuousOn.neg.mul ha).mul hw

-- Finite inverse transport by subtracting the public half-line identities.
-- WeightedTailWindowMass.finite_inverse has this argument but is private.
private lemma finite_inverse_Q {x B : ℝ} (hx : 2 ≤ x) (hxB : x ≤ B) :
    Q x = a x * weightedTail psiErrorKernel x +
      (∫ t in x..B, v t * weightedTail psiErrorKernel t) +
      endpointDefect psiErrorKernel B := by
  have hk := kernel_integrable (show 1 ≤ x by linarith)
  obtain ⟨hIx, hQx⟩ := inverse hx hk
  obtain ⟨_, hQB⟩ := inverse (hx.trans hxB) (hk.mono_set (Ioi_subset_Ioi hxB))
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hIx hxB
  change tail psiErrorKernel x = _
  unfold endpointDefect
  linarith only [hQx, hQB, hsplit]

private def inverseWeight (t : ℝ) : ℝ := v t / (a t * sqrt t)

private lemma inverseWeight_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ inverseWeight t :=
  div_nonneg (v_nonneg ht) (mul_nonneg (a_pos ht).le (sqrt_nonneg t))

private lemma inverseWeight_continuousOn {Y B : ℝ} (hY : 1 < Y) :
    ContinuousOn inverseWeight (Icc Y B) := by
  intro t ht
  have ht1 := hY.trans_le ht.1
  have ht0 := zero_lt_one.trans ht1
  have hl := log_pos ht1
  have hc := continuousAt_log ht0.ne'
  have ha : ContinuousAt a t := (hc.pow 2).div (hc.const_add 1) (by positivity)
  have hv : ContinuousAt v t :=
    (hc.mul (hc.add_const 2)).div
      (continuousAt_id.mul ((hc.const_add 1).pow 2)) (by positivity)
  exact (hv.div (ha.mul continuous_sqrt.continuousAt)
    (mul_ne_zero (a_pos ht1).ne' (sqrt_pos.2 ht0).ne')).continuousWithinAt

private lemma v_div_a_le {t : ℝ} (ht : exp 1 ≤ t) : v t / a t ≤ 2 / t := by
  have ht0 := (exp_pos 1).trans_le ht
  have hl : 1 ≤ log t := by
    simpa only [log_exp] using (log_le_log_iff (exp_pos 1) ht0).2 ht
  have ht1 : 1 < t := lt_of_lt_of_le one_lt_two (two_le_exp_one.trans ht)
  have ha : (1 / 2 : ℝ) ≤ a t := by
    unfold a
    apply (le_div_iff₀ (by linarith : 0 < 1 + log t)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2 * log t + 1 by linarith)]
  apply (div_le_iff₀ (a_pos ht1)).2
  calc
    v t ≤ 1 / t := v_le_inv ht1
    _ = (2 / t) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- Coefficient of the constant center in the baseline after division by `sqrt x`. -/
private def centerCoefficient (B x : ℝ) : ℝ :=
  1 / sqrt x + ∫ t in x..B, inverseWeight t

/-- The transported baseline divided by `sqrt x`. -/
private def baselineOverSqrt (B c x : ℝ) : ℝ :=
  c * centerCoefficient B x - endpointDefect psiErrorKernel B

private lemma centerCoefficient_antitoneOn {Y B : ℝ} (hY : 1 < Y) :
    AntitoneOn (centerCoefficient B) (Icc Y B) := by
  intro x hx y hy hxy
  have hsx := sqrt_pos.2 (zero_lt_one.trans (hY.trans_le hx.1))
  have hix : IntervalIntegrable inverseWeight volume x B :=
    ((inverseWeight_continuousOn hY).mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
      hx.2
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc x B)] inverseWeight := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact inverseWeight_nonneg (hY.trans_le (hx.1.trans ht.1.le))
  exact add_le_add (one_div_le_one_div_of_le hsx (sqrt_le_sqrt hxy))
    (intervalIntegral.integral_mono_interval hxy hy.2 le_rfl hnonneg hix)

private lemma baseline_sign {Y M B : ℝ} (c : ℝ) (hY : 1 < Y)
    (hYM : Y ≤ M) (hMB : M ≤ B) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ((∀ x ∈ Icc Y M, e * baselineOverSqrt B c x ≤ 0) ∨
        (∀ x ∈ Icc M B, e * baselineOverSqrt B c x ≤ 0)) := by
  have hM : M ∈ Icc Y B := ⟨hYM, hMB⟩
  have hanti := centerCoefficient_antitoneOn (B := B) hY
  by_cases hc : 0 ≤ c
  · have hbase : AntitoneOn (baselineOverSqrt B c) (Icc Y B) := by
      intro x hx y hy hxy
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hanti hx hy hxy) hc) _
    by_cases hs : baselineOverSqrt B c M ≤ 0
    · refine ⟨1, Or.inl rfl, Or.inr (fun x hx => ?_)⟩
      simpa only [one_mul] using (hbase hM ⟨hYM.trans hx.1, hx.2⟩ hx.1).trans hs
    · refine ⟨-1, Or.inr rfl, Or.inl (fun x hx => ?_)⟩
      have h := hbase ⟨hx.1, hx.2.trans hMB⟩ hM hx.2
      rw [neg_one_mul]
      exact neg_nonpos.mpr ((le_of_not_ge hs).trans h)
  · have hbase : MonotoneOn (baselineOverSqrt B c) (Icc Y B) := by
      intro x hx y hy hxy
      exact sub_le_sub_right (mul_le_mul_of_nonpos_left (hanti hx hy hxy) (le_of_not_ge hc)) _
    by_cases hs : baselineOverSqrt B c M ≤ 0
    · refine ⟨1, Or.inl rfl, Or.inl (fun x hx => ?_)⟩
      simpa only [one_mul] using (hbase ⟨hx.1, hx.2.trans hMB⟩ hM hx.2).trans hs
    · refine ⟨-1, Or.inr rfl, Or.inr (fun x hx => ?_)⟩
      have h := hbase hM ⟨hYM.trans hx.1, hx.2⟩ hx.1
      rw [neg_one_mul]
      exact neg_nonpos.mpr ((le_of_not_ge hs).trans h)

private lemma transport_residual_le {Y B x : ℝ} (c : ℝ) (hY : exp 1 ≤ Y)
    (hx : x ∈ Icc Y B) :
    sqrt x * |-Q x - baselineOverSqrt B c x| ≤
      |robinSignal x - c| + 2 * (∫ t in Y..B, |robinSignal t - c| / t) := by
  have hY2 := two_le_exp_one.trans hY
  have hY1 : 1 < Y := lt_of_lt_of_le one_lt_two hY2
  have hY0 := zero_lt_one.trans hY1
  have hsx := sqrt_pos.2 (hY0.trans_le hx.1)
  have hsc := robinSignal_continuousOn (B := B) hY2
  have hw := inverseWeight_continuousOn (B := B) hY1
  have hxsub : Icc x B ⊆ Icc Y B := Icc_subset_Icc_left hx.1
  have hleft : robinSignal x / sqrt x = -(a x * weightedTail psiErrorKernel x) := by
    unfold robinSignal
    field_simp [hsx.ne'] <;> ring
  have htail :
      (∫ t in x..B, inverseWeight t * robinSignal t) =
        -(∫ t in x..B, v t * weightedTail psiErrorKernel t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 := hY1.trans_le (hxsub (uIcc_of_le hx.2 ▸ ht)).1
    unfold inverseWeight robinSignal
    field_simp [(a_pos ht1).ne', (sqrt_pos.2 (zero_lt_one.trans ht1)).ne'] <;> ring
  have hsplit :
      (∫ t in x..B, inverseWeight t * (robinSignal t - c)) =
        (∫ t in x..B, inverseWeight t * robinSignal t) -
          c * (∫ t in x..B, inverseWeight t) := by
    have h₁ : IntervalIntegrable (fun t => inverseWeight t * robinSignal t) volume x B :=
      ((hw.mul hsc).mono hxsub).intervalIntegrable_of_Icc hx.2
    have h₂ : IntervalIntegrable (fun t => c * inverseWeight t) volume x B :=
      ((hw.const_mul c).mono hxsub).intervalIntegrable_of_Icc hx.2
    rw [← intervalIntegral.integral_const_mul c inverseWeight,
      ← intervalIntegral.integral_sub h₁ h₂]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  have hres : -Q x - baselineOverSqrt B c x =
      (robinSignal x - c) / sqrt x +
        (∫ t in x..B, inverseWeight t * (robinSignal t - c)) := by
    rw [baselineOverSqrt, centerCoefficient, finite_inverse_Q (hY2.trans hx.1) hx.2,
      sub_div, hleft, hsplit, htail]
    ring
  let k : ℝ → ℝ := fun t => sqrt x * (inverseWeight t * (robinSignal t - c))
  have hscaled : sqrt x * (-Q x - baselineOverSqrt B c x) =
      (robinSignal x - c) + ∫ t in x..B, k t := by
    rw [hres, mul_add, ← intervalIntegral.integral_const_mul (sqrt x)]
    change sqrt x * ((robinSignal x - c) / sqrt x) + (∫ t in x..B, k t) = _
    have hcancel : sqrt x * ((robinSignal x - c) / sqrt x) = robinSignal x - c := by
      field_simp [hsx.ne'] <;> ring
    rw [hcancel]
  let f : ℝ → ℝ := fun t => |robinSignal t - c| / t
  have hf : ContinuousOn f (Icc Y B) :=
    (hsc.sub continuousOn_const).abs.div continuousOn_id (fun t ht => (hY0.trans_le ht.1).ne')
  have hk : ContinuousOn k (Icc Y B) :=
    (hw.mul (hsc.sub continuousOn_const)).const_mul (sqrt x)
  have hdom (t : ℝ) (ht : t ∈ Icc x B) : |k t| ≤ 2 * f t := by
    have hxt : x ≤ t := ht.1
    have hYt := hx.1.trans hxt
    have ht1 := hY1.trans_le hYt
    have hst := sqrt_pos.2 (zero_lt_one.trans ht1)
    have hratio : sqrt x / sqrt t ≤ 1 := (div_le_one hst).2 (sqrt_le_sqrt hxt)
    have hcoef := v_div_a_le (hY.trans hYt)
    have hnonneg := div_nonneg (v_nonneg ht1) (a_pos ht1).le
    dsimp only [k, f]
    rw [abs_mul, abs_of_nonneg hsx.le, abs_mul, abs_of_nonneg (inverseWeight_nonneg ht1)]
    calc
      _ = (sqrt x / sqrt t * (v t / a t)) * |robinSignal t - c| := by
        unfold inverseWeight
        field_simp [(a_pos ht1).ne', hst.ne'] <;> ring
      _ ≤ (1 * (2 / t)) * |robinSignal t - c| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hratio hcoef hnonneg zero_le_one) (abs_nonneg _)
      _ = _ := by ring
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioc Y B)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact div_nonneg (abs_nonneg _) (hY0.trans ht.1).le
  have htail_le : |∫ t in x..B, k t| ≤ 2 * (∫ t in Y..B, f t) := by
    calc
      _ ≤ ∫ t in x..B, |k t| := intervalIntegral.abs_integral_le_integral_abs hx.2
      _ ≤ ∫ t in x..B, 2 * f t :=
        intervalIntegral.integral_mono_on hx.2 ((hk.abs.mono hxsub).intervalIntegrable_of_Icc hx.2)
          (((hf.const_mul 2).mono hxsub).intervalIntegrable_of_Icc hx.2) hdom
      _ = 2 * (∫ t in x..B, f t) := intervalIntegral.integral_const_mul 2 f
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl hf0
          (hf.intervalIntegrable_of_Icc (hx.1.trans hx.2))) (by norm_num)
  calc
    _ = |sqrt x * (-Q x - baselineOverSqrt B c x)| := by
      rw [abs_mul, abs_of_nonneg hsx.le]
    _ ≤ _ := by
      rw [hscaled]
      exact (abs_add_le _ _).trans (add_le_add_left htail_le _)

private lemma log_weight_cauchy_schwarz {F : ℝ → ℝ} {Y B : ℝ}
    (hY : 0 < Y) (hYB : Y ≤ B) (hF : ContinuousOn F (Icc Y B)) :
    (∫ t in Y..B, |F t| / t) ≤
      sqrt (log (B / Y) * (∫ t in Y..B, F t ^ 2 / t)) := by
  let f : ℝ → ℝ := fun t => |F t| / sqrt t
  let g : ℝ → ℝ := fun t => 1 / sqrt t
  let μ := volume.restrict (Ioc Y B)
  have hs (t : ℝ) (ht : t ∈ Icc Y B) : 0 < sqrt t := sqrt_pos.2 (hY.trans_le ht.1)
  have hc : ContinuousOn f (Icc Y B) :=
    hF.abs.div continuous_sqrt.continuousOn (fun t ht => (hs t ht).ne')
  have hd : ContinuousOn g (Icc Y B) :=
    continuousOn_const.div continuous_sqrt.continuousOn (fun t ht => (hs t ht).ne')
  have hf : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by
    have hmeas : AEStronglyMeasurable f μ :=
      (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq hmeas]
    exact ((hc.pow 2).intervalIntegrable_of_Icc hYB).1
  have hg : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by
    have hmeas : AEStronglyMeasurable g μ :=
      (hd.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq hmeas]
    exact ((hd.pow 2).intervalIntegrable_of_Icc hYB).1
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ (fun t => div_nonneg (abs_nonneg _) (sqrt_nonneg t))
  have hg0 : 0 ≤ᵐ[μ] g := ae_of_all _ (fun t => div_nonneg zero_le_one (sqrt_nonneg t))
  have hconj : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf0 hg0 hf hg
  simp only [rpow_two, ← sqrt_eq_rpow] at H
  have hprod : (∫ t in Y..B, f t * g t) = ∫ t in Y..B, |F t| / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [f, g]
    rw [div_mul_div_comm, mul_one, ← pow_two, sq_sqrt (hY.trans_le (uIcc_of_le hYB ▸ ht).1).le]
  have hf_sq : (∫ t in Y..B, f t ^ 2) = ∫ t in Y..B, F t ^ 2 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [f]
    rw [div_pow, sq_abs, sq_sqrt (hY.trans_le (uIcc_of_le hYB ▸ ht).1).le]
  have hg_sq : (∫ t in Y..B, g t ^ 2) = log (B / Y) := by
    rw [← integral_inv_of_pos hY (hY.trans_le hYB)]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [g]
    rw [div_pow, one_pow, sq_sqrt (hY.trans_le (uIcc_of_le hYB ▸ ht).1).le, one_div]
  change (∫ t in Ioc Y B, f t * g t) ≤
    sqrt (∫ t in Ioc Y B, f t ^ 2) * sqrt (∫ t in Ioc Y B, g t ^ 2) at H
  simp only [intervalIntegral.integral_of_le hYB] at hprod hf_sq hg_sq ⊢
  rw [hprod, hf_sq, hg_sq] at H
  have hlog := log_nonneg ((one_le_div₀ hY).2 hYB)
  rw [sqrt_mul hlog, mul_comm (sqrt (log (B / Y)))]
  exact H

/-- One adjacent interval has a signed complete-tail mass bounded by the squared
error of the actual Robin signal about any constant on the full window. -/
theorem exists_opposite_mass_le {Y M B : ℝ} (c : ℝ) (hY : exp 1 ≤ Y)
    (hYM : Y ≤ M) (hMB : M ≤ B) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ((∫ x in Y..M, max (-(e * Q x)) 0 / sqrt x) ≤
          (1 + 2 * log (B / Y)) * sqrt (log (B / Y) * varianceAbout Y B c) ∨
        (∫ x in M..B, max (-(e * Q x)) 0 / sqrt x) ≤
          (1 + 2 * log (B / Y)) * sqrt (log (B / Y) * varianceAbout Y B c)) := by
  have hY2 := two_le_exp_one.trans hY
  have hY1 : 1 < Y := lt_of_lt_of_le one_lt_two hY2
  have hY0 := zero_lt_one.trans hY1
  have hYB := hYM.trans hMB
  have hB0 := hY0.trans_le hYB
  have hlog0 := log_nonneg ((one_le_div₀ hY0).2 hYB)
  let f : ℝ → ℝ := fun t => |robinSignal t - c| / t
  let A := ∫ t in Y..B, f t
  have hf : ContinuousOn f (Icc Y B) :=
    ((robinSignal_continuousOn hY2).sub continuousOn_const).abs.div continuousOn_id
      (fun _ ht => (hY0.trans_le ht.1).ne')
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hYB
    (fun t ht => div_nonneg (abs_nonneg _) (hY0.trans_le ht.1).le)
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioc Y B)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact div_nonneg (abs_nonneg _) (hY0.trans ht.1).le
  have hCS : A ≤ sqrt (log (B / Y) * varianceAbout Y B c) :=
    log_weight_cauchy_schwarz hY0 hYB ((robinSignal_continuousOn hY2).sub continuousOn_const)
  obtain ⟨e, he, hsign⟩ := baseline_sign c hY1 hYM hMB
  refine ⟨e, he, ?_⟩
  have bound {L U : ℝ} (hYL : Y ≤ L) (hLU : L ≤ U) (hUB : U ≤ B)
      (hfixed : ∀ x ∈ Icc L U, e * baselineOverSqrt B c x ≤ 0) :
      (∫ x in L..U, max (-(e * Q x)) 0 / sqrt x) ≤
        (1 + 2 * log (B / Y)) * sqrt (log (B / Y) * varianceAbout Y B c) := by
    have hsub : Icc L U ⊆ Icc Y B := Icc_subset_Icc hYL hUB
    have hQ : ContinuousOn Q (Icc L U) :=
      (kernel_integrable hY1.le).continuousOn_Ici_primitive_Ioi.mono
        (fun _ ht => hYL.trans ht.1)
    have hmass : ContinuousOn (fun x => max (-(e * Q x)) 0 / sqrt x) (Icc L U) :=
      ((hQ.const_mul e).neg.sup continuousOn_const).div continuous_sqrt.continuousOn
        (fun _ hx => (sqrt_pos.2 (hY0.trans_le (hsub hx).1)).ne')
    have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Icc Y B) :=
      continuousOn_id.inv₀ (fun _ hx => (hY0.trans_le hx.1).ne')
    have hbound (x : ℝ) (hx : x ∈ Icc L U) :
        max (-(e * Q x)) 0 / sqrt x ≤ f x + (2 * A) * x⁻¹ := by
      have hx0 := hY0.trans_le (hsub hx).1
      have hsx := sqrt_pos.2 hx0
      have hbase := hfixed x hx
      have hpart : max (-(e * Q x)) 0 ≤ |-Q x - baselineOverSqrt B c x| := by
        refine max_le ?_ (abs_nonneg _)
        rcases he with rfl | rfl
        · simp only [one_mul] at hbase ⊢
          linarith only [hbase, le_abs_self (-Q x - baselineOverSqrt B c x)]
        · simp only [neg_one_mul, neg_neg] at hbase ⊢
          linarith only [hbase, neg_le_abs (-Q x - baselineOverSqrt B c x)]
      have hres := transport_residual_le c hY (hsub hx)
      change sqrt x * |-Q x - baselineOverSqrt B c x| ≤ |robinSignal x - c| + 2 * A at hres
      calc
        _ ≤ |-Q x - baselineOverSqrt B c x| / sqrt x :=
          div_le_div_of_nonneg_right hpart hsx.le
        _ = (sqrt x * |-Q x - baselineOverSqrt B c x|) / sqrt x ^ 2 := by
          field_simp [hsx.ne'] <;> ring
        _ = (sqrt x * |-Q x - baselineOverSqrt B c x|) / x := by
          rw [sq_sqrt hx0.le]
        _ ≤ (|robinSignal x - c| + 2 * A) / x := div_le_div_of_nonneg_right hres hx0.le
        _ = _ := by dsimp only [f]; ring
    have hF : IntervalIntegrable f volume L U := (hf.mono hsub).intervalIntegrable_of_Icc hLU
    have hJ : IntervalIntegrable (fun x : ℝ => (2 * A) * x⁻¹) volume L U :=
      ((hinv.const_mul (2 * A)).mono hsub).intervalIntegrable_of_Icc hLU
    have hinv0 : 0 ≤ᵐ[volume.restrict (Ioc Y B)] (fun x : ℝ => x⁻¹) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact inv_nonneg.mpr (hY0.trans ht.1).le
    have hlength : (∫ x in L..U, x⁻¹) ≤ log (B / Y) := by
      rw [← integral_inv_of_pos hY0 hB0]
      exact intervalIntegral.integral_mono_interval hYL hLU hUB hinv0
        (hinv.intervalIntegrable_of_Icc hYB)
    have hlocal : (∫ x in L..U, f x) ≤ A :=
      intervalIntegral.integral_mono_interval hYL hLU hUB hf0
        (hf.intervalIntegrable_of_Icc hYB)
    calc
      _ ≤ ∫ x in L..U, f x + (2 * A) * x⁻¹ :=
        intervalIntegral.integral_mono_on hLU (hmass.intervalIntegrable_of_Icc hLU)
          (hF.add hJ) hbound
      _ = (∫ x in L..U, f x) + (2 * A) * (∫ x in L..U, x⁻¹) := by
        rw [intervalIntegral.integral_add hF hJ, intervalIntegral.integral_const_mul]
      _ ≤ A + (2 * A) * log (B / Y) :=
        add_le_add hlocal (mul_le_mul_of_nonneg_left hlength (mul_nonneg (by norm_num) hA0))
      _ = (1 + 2 * log (B / Y)) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCS (by linarith only [hlog0])
  exact hsign.elim (fun h => Or.inl (bound le_rfl hYM hMB h))
    (fun h => Or.inr (bound hYM hMB le_rfl h))

/-- A single zero with real part `β > 1/2` forces centered Robin variance at least
`Y^r` on every sufficiently late window `[Y, Y^b]` whenever `0 < r < 2*b*(β-1/2)`. -/
theorem off_line_zero_forces_eventual_centered_variance
    (off_line_zero_forces_complete_window_mass :
      ∀ {z₀ : ℂ}, riemannZeta z₀ = 0 → 1 / 2 < z₀.re →
        ∀ {b ε : ℝ}, 1 < b → 0 < ε →
          ∀ᶠ Y : ℝ in atTop, ∀ e : ℝ, e = 1 ∨ e = -1 →
            Y ^ (b * (z₀.re - 1 / 2) - ε) ≤
              ∫ x in Y..Y ^ b, max (-(e * Q x)) 0 / sqrt x)
    {z₀ : ℂ} (hz : riemannZeta z₀ = 0) (hβ : 1 / 2 < z₀.re)
    {b r : ℝ} (hb : 1 < b) (hr : 0 < r) (hrb : r < 2 * b * (z₀.re - 1 / 2)) :
    ∀ᶠ Y : ℝ in atTop, Y ^ r ≤ centeredVariance Y b := by
  let δ := z₀.re - 1 / 2
  have hδ : 0 < δ := sub_pos.mpr hβ
  have hrb' : r < 2 * b * δ := hrb
  have hd0 : max 1 ((r / 2) / δ) < b :=
    max_lt hb ((div_lt_iff₀ hδ).2 (by linarith only [hrb']))
  obtain ⟨d, hmaxd, hdb⟩ := exists_between hd0
  have hd : 1 < d := (le_max_left _ _).trans_lt hmaxd
  have hdpos := zero_lt_one.trans hd
  have hrd : r / 2 < d * δ :=
    (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hmaxd)
  obtain ⟨s, hrs, hsd⟩ := exists_between hrd
  let ε := (d * δ - s) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hsd)
  have hleftExponent : s ≤ d * δ - ε := by
    dsimp only [ε]
    linarith only [hsd]
  have hrightExponent : s ≤ d * ((b / d) * δ - ε / d) := by
    have heq : d * ((b / d) * δ - ε / d) = b * δ - ε := by
      field_simp [hdpos.ne'] <;> ring
    rw [heq]
    exact hleftExponent.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hdb.le hδ.le) ε)
  have hleft := off_line_zero_forces_complete_window_mass hz hβ hd hε
  have hright0 :=
    off_line_zero_forces_complete_window_mass hz hβ
      ((one_lt_div hdpos).2 hdb) (div_pos hε hdpos)
  have hright := (tendsto_rpow_atTop hdpos).eventually hright0
  have hgap : 0 < 2 * s - r := by linarith only [hrs]
  let C := (1 + 2 * (b - 1)) ^ 2 * (b - 1)
  have hgrowth := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hgap).const_mul_left C).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (exp 1), hleft, hright, hgrowth]
    with Y hY hL hR hlogGrowth
  have hY0 := (exp_pos 1).trans_le hY
  have hY1 : 1 ≤ Y := one_le_two.trans (two_le_exp_one.trans hY)
  have hlogY : 1 ≤ log Y := by
    simpa only [log_exp] using (log_le_log_iff (exp_pos 1) hY0).2 hY
  have hYM : Y ≤ Y ^ d := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hY1 hd.le
  have hMB : Y ^ d ≤ Y ^ b := rpow_le_rpow_of_exponent_le hY1 hdb.le
  have hYB := hYM.trans hMB
  let c := robinMean Y (Y ^ b)
  let L := log (Y ^ b / Y)
  let V := centeredVariance Y b
  have hLform : L = (b - 1) * log Y := by
    dsimp only [L]
    rw [log_div (rpow_pos_of_pos hY0 _).ne' hY0.ne', log_rpow hY0]
    ring
  have hL0 : 0 ≤ L := log_nonneg ((one_le_div₀ hY0).2 hYB)
  have hfactor0 : 0 ≤ 1 + 2 * L := by linarith only [hL0]
  have hV0 : 0 ≤ V := by
    change 0 ≤ ∫ x in Y..Y ^ b, (robinSignal x - c) ^ 2 / x
    exact intervalIntegral.integral_nonneg hYB
      (fun x hx => div_nonneg (sq_nonneg _) (hY0.trans_le hx.1).le)
  obtain ⟨e, he, hupper⟩ := exists_opposite_mass_le c hY hYM hMB
  have hmass : Y ^ s ≤ (1 + 2 * L) * sqrt (L * V) := by
    rcases hupper with hU | hU
    · exact (rpow_le_rpow_of_exponent_le hY1 hleftExponent).trans ((hL e he).trans hU)
    · have hR' := hR e he
      rw [← rpow_mul hY0.le d ((b / d) * δ - ε / d), ← rpow_mul hY0.le d (b / d),
        show d * (b / d) = b by field_simp [hdpos.ne'] <;> ring] at hR'
      exact (rpow_le_rpow_of_exponent_le hY1 hrightExponent).trans (hR'.trans hU)
  have hsq : (Y ^ s) ^ 2 ≤ (1 + 2 * L) ^ 2 * (L * V) := by
    have h := (sq_le_sq₀ (rpow_nonneg hY0.le s)
      (mul_nonneg hfactor0 (sqrt_nonneg (L * V)))).2 hmass
    rwa [mul_pow, sq_sqrt (mul_nonneg hL0 hV0)] at h
  have hlogGrowth' : C * log Y ^ 3 ≤ Y ^ (2 * s - r) := by
    have h := le_abs_self (C * log Y ^ 3)
    have hnorm : |C * log Y ^ 3| ≤ Y ^ (2 * s - r) := by
      simpa only [Real.norm_eq_abs, rpow_ofNat, one_mul,
        abs_of_nonneg (rpow_nonneg hY0.le (2 * s - r))] using hlogGrowth
    exact h.trans hnorm
  have hscale : (1 + 2 * L) ^ 2 * L ≤ Y ^ (2 * s - r) := by
    have hlin : 1 + 2 * L ≤ (1 + 2 * (b - 1)) * log Y := by
      rw [hLform]
      nlinarith only [hlogY]
    have hsq' := (sq_le_sq₀ hfactor0 (hfactor0.trans hlin)).2 hlin
    calc
      _ ≤ ((1 + 2 * (b - 1)) * log Y) ^ 2 * L := mul_le_mul_of_nonneg_right hsq' hL0
      _ = C * log Y ^ 3 := by rw [hLform]; dsimp only [C]; ring
      _ ≤ _ := hlogGrowth'
  change Y ^ r ≤ V
  apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos hY0 (2 * s - r))).1
  calc
    Y ^ r * Y ^ (2 * s - r) = (Y ^ s) ^ 2 := by
      rw [pow_two, ← rpow_add hY0, ← rpow_add hY0]
      congr 1
      ring
    _ ≤ ((1 + 2 * L) ^ 2 * L) * V := by simpa only [mul_assoc] using hsq
    _ ≤ Y ^ (2 * s - r) * V := mul_le_mul_of_nonneg_right hscale hV0
    _ = V * Y ^ (2 * s - r) := mul_comm _ _

end D5.S3.Weil.Mertens.IntegratedExplicit.RobinCenteredVariance
