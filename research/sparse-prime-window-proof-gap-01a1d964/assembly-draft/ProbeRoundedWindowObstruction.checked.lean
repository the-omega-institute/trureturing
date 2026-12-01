import D5.S3.Weil.Mertens.IntegratedExplicit.ProbeOscillatoryCount
import D5.S3.Weil.Mertens.IntegratedExplicit.ProbeLogJumpRounding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DraftRoundedWindowObstruction

open DraftOscillatoryCount
open DraftLogJumpRounding (logCount exists_binary_log_count)

/-- The integrand of the actual tail of the finite log-weighted count. -/
def roundedTailKernel (c : ℕ → ℝ) (x : ℝ) : ℝ := (logCount c x - x) / x ^ 2

def roundedTail (c : ℕ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi x, roundedTailKernel c t

def roundedSignedMass (c : ℕ → ℝ) (A B : ℝ) : ℝ :=
  ∫ x in A..B, roundedTail c x / Real.sqrt x

def roundedNegativeMass (c : ℕ → ℝ) (A B : ℝ) : ℝ :=
  ∫ x in A..B, max (-roundedTail c x) 0 / Real.sqrt x

private lemma one_le_of_eight_le {x : ℝ} (hx : 8 ≤ x) : 1 ≤ x :=
  (by norm_num : (1 : ℝ) ≤ 8).trans hx

private lemma pos_of_eight_le {x : ℝ} (hx : 8 ≤ x) : 0 < x :=
  zero_lt_one.trans_le (one_le_of_eight_le hx)

private lemma continuousOn_countSlope : ContinuousOn countSlope (Ici (8 : ℝ)) := by
  have hpow (p : ℝ) : ContinuousOn (fun x : ℝ => x ^ p) (Ici (8 : ℝ)) :=
    fun x hx => (Real.continuousAt_rpow_const x p
      (Or.inl (pos_of_eight_le hx).ne')).continuousWithinAt
  have hu : ContinuousOn phase (Ici (8 : ℝ)) := hpow (1 / 6)
  have hs := Real.continuous_sin.comp_continuousOn' hu
  have hc := Real.continuous_cos.comp_continuousOn' hu
  unfold countSlope
  exact (((continuousOn_const.sub (continuousOn_const.mul (hpow (-1 / 2)))).add
    ((continuousOn_const.mul (hpow (-1 / 3))).mul hs)).sub
    ((continuousOn_const.mul (hpow (-1 / 6))).mul hc)).add (continuousOn_const.mul hs)

private lemma density_bounds (x : ℝ) (hx : 8 ≤ x) :
    0 ≤ countSlope x / Real.log x ∧ countSlope x / Real.log x ≤ 1 := by
  have hlog8 : (4 / 3 : ℝ) ≤ Real.log 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    linarith only [Real.log_two_gt_d9]
  have hlog := hlog8.trans (Real.log_le_log (by norm_num) hx)
  have hlogpos : 0 < Real.log x := by linarith only [hlog]
  obtain ⟨hslo, hshi⟩ := countSlope_bounds (one_le_of_eight_le hx)
  exact ⟨div_nonneg (by linarith only [hslo]) hlogpos.le, (div_le_one hlogpos).2 (hshi.trans hlog)⟩

private lemma logCount_jump (c : ℕ → ℝ) (n : ℕ) :
    logCount c ((n + 1 : ℕ) : ℝ) - logCount c (n : ℝ) =
      Real.log ((n + 1 : ℕ) : ℝ) * c (n + 1) := by
  simp only [logCount, Nat.floor_natCast]
  rw [Finset.sum_Icc_succ_top (Nat.zero_le (n + 1))]
  ring

private lemma measurable_logCount (c : ℕ → ℝ) : Measurable (logCount c) := by
  let partialSum (m : ℕ) : ℝ := ∑ n ∈ Finset.Icc 0 m, Real.log (n : ℝ) * c n
  exact (measurable_of_countable partialSum).comp Nat.measurable_floor

private def countErrorConstant : ℝ := |count 8| + 16

private lemma countErrorConstant_nonneg : 0 ≤ countErrorConstant := by
  unfold countErrorConstant
  linarith only [abs_nonneg (count 8)]

private lemma log_le_four_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith only [h]

section RoundingError

variable {c : ℕ → ℝ}
variable (hround : ∀ x : ℝ, 8 ≤ x → |logCount c x - count x| ≤ |count 8| + 4 * Real.log x)

include hround in
private lemma rounded_count_error {x : ℝ} (hx : 8 ≤ x) :
    |logCount c x - count x| ≤ countErrorConstant * x ^ (1 / 4 : ℝ) := by
  have hpow : 1 ≤ x ^ (1 / 4 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (one_le_of_eight_le hx) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hconst : |count 8| ≤ |count 8| * x ^ (1 / 4 : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (abs_nonneg (count 8))
  apply (hround x hx).trans
  unfold countErrorConstant
  rw [add_mul]
  linarith only [hconst, log_le_four_rpow (pos_of_eight_le hx)]

include hround in
include hround in
private lemma rounded_count_pnt : Tendsto (fun x : ℝ => logCount c x / x) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (g := fun x : ℝ => (countErrorConstant + 3 / 2) * x ^ (-1 / 6 : ℝ))
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
    have hx₀ := pos_of_eight_le hx
    have hratio : logCount c x / x - 1 = (logCount c x - x) / x := by
      rw [sub_div, div_self hx₀.ne']
    have hpow : x ^ (5 / 6 : ℝ) / x = x ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_sub_one hx₀.ne', show (5 / 6 : ℝ) - 1 = -1 / 6 by norm_num]
    have hquarter : x ^ (1 / 4 : ℝ) ≤ x ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_of_eight_le hx) (by norm_num)
    have hcount : |logCount c x - x| ≤ (countErrorConstant + 3 / 2) * x ^ (5 / 6 : ℝ) := by
      calc
        _ = |(logCount c x - count x) + (count x - x)| := by congr 1 <;> ring
        _ ≤ |logCount c x - count x| + |count x - x| := abs_add_le _ _
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add ((rounded_count_error hround hx).trans
            (mul_le_mul_of_nonneg_left hquarter countErrorConstant_nonneg))
            (count_error (one_le_of_eight_le hx))
    rw [Real.norm_eq_abs, hratio, abs_div, abs_of_pos hx₀]
    calc
      _ ≤ ((countErrorConstant + 3 / 2) * x ^ (5 / 6 : ℝ)) / x :=
        div_le_div_of_nonneg_right hcount hx₀.le
      _ = _ := by rw [mul_div_assoc, hpow]
  · have h : Tendsto (fun x : ℝ => x ^ (-1 / 6 : ℝ)) atTop (𝓝 0) := by
      simpa only [neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 6 : ℝ)))
    simpa only [mul_zero] using h.const_mul (countErrorConstant + 3 / 2)

private def errorKernel (c : ℕ → ℝ) (t : ℝ) : ℝ := (logCount c t - count t) / t ^ 2

private lemma tailKernel_sub (c : ℕ → ℝ) (t : ℝ) :
    roundedTailKernel c t - tailKernel t = errorKernel c t := by
  unfold roundedTailKernel tailKernel errorKernel
  rw [← sub_div]
  congr 1 <;> ring

include hround in
private lemma abs_errorKernel_le {t : ℝ} (ht : 8 ≤ t) :
    |errorKernel c t| ≤ countErrorConstant * t ^ (-7 / 4 : ℝ) := by
  rw [errorKernel, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ (countErrorConstant * t ^ (1 / 4 : ℝ)) / t ^ 2 :=
      div_le_div_of_nonneg_right (rounded_count_error hround ht) (sq_nonneg t)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_two t, ← Real.rpow_sub (pos_of_eight_le ht),
        show (1 / 4 : ℝ) - 2 = -7 / 4 by norm_num]

include hround in
private lemma integrableOn_errorKernel {x : ℝ} (hx : 8 ≤ x) :
    IntegrableOn (errorKernel c) (Ioi x) := by
  have hcount : ContinuousOn count (Ioi x) := fun t ht =>
    (hasDerivAt_count ((pos_of_eight_le hx).trans (mem_Ioi.mp ht))).continuousAt.continuousWithinAt
  have hsq : Measurable (fun t : ℝ => t ^ (2 : ℕ)) := measurable_id.pow_const 2
  have hmeas : AEStronglyMeasurable (errorKernel c) (volume.restrict (Ioi x)) :=
    ((measurable_logCount c).aestronglyMeasurable.sub
      (hcount.aestronglyMeasurable measurableSet_Ioi)).div₀ hsq.aestronglyMeasurable
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 / 4 : ℝ) < -1)
    (pos_of_eight_le hx)).const_mul countErrorConstant).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi x) measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using abs_errorKernel_le hround (hx.trans (mem_Ioi.mp ht).le)

include hround in
private lemma integrableOn_roundedTailKernel {x : ℝ} (hx : 8 ≤ x) :
    IntegrableOn (roundedTailKernel c) (Ioi x) := by
  refine ((integrableOn_tailKernel (one_le_of_eight_le hx)).add
    (integrableOn_errorKernel hround hx)).congr_fun ?_ measurableSet_Ioi
  intro t _
  change tailKernel t + errorKernel c t = roundedTailKernel c t
  rw [← tailKernel_sub]
  ring

include hround in
private lemma roundedTail_error {x : ℝ} (hx : 8 ≤ x) :
    |roundedTail c x - integratedTail x| ≤ (4 / 3 : ℝ) * countErrorConstant * x ^ (-3 / 4 : ℝ) := by
  have hdiff : roundedTail c x - integratedTail x = ∫ t in Ioi x, errorKernel c t := by
    unfold roundedTail integratedTail
    rw [← MeasureTheory.integral_sub (integrableOn_roundedTailKernel hround hx)
      (integrableOn_tailKernel (one_le_of_eight_le hx))]
    exact integral_congr_ae (Eventually.of_forall (tailKernel_sub c))
  rw [hdiff]
  calc
    _ ≤ ∫ t in Ioi x, countErrorConstant * t ^ (-7 / 4 : ℝ) := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 / 4 : ℝ) < -1)
          (pos_of_eight_le hx)).const_mul countErrorConstant)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi x) measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using abs_errorKernel_le hround (hx.trans (mem_Ioi.mp ht).le)
    _ = _ := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-7 / 4 : ℝ) < -1) (pos_of_eight_le hx),
        show (-7 / 4 : ℝ) + 1 = -3 / 4 by norm_num]
      ring

private def windowMajorant (x : ℝ) : ℝ := (4 / 3 : ℝ) * countErrorConstant * x ^ (-5 / 4 : ℝ)

private lemma windowMajorant_nonneg {x : ℝ} (hx : 8 ≤ x) : 0 ≤ windowMajorant x :=
  mul_nonneg (mul_nonneg (by norm_num) countErrorConstant_nonneg)
    (Real.rpow_nonneg (pos_of_eight_le hx).le _)

private lemma windowMajorant_integrable : IntegrableOn windowMajorant (Ioi (8 : ℝ)) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 8)).const_mul
    ((4 / 3 : ℝ) * countErrorConstant)

private def windowError : ℝ := ∫ t in Ioi (8 : ℝ), windowMajorant t

private lemma windowError_nonneg : 0 ≤ windowError :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht => windowMajorant_nonneg (mem_Ioi.mp ht).le)

include hround in
private lemma weighted_tail_error {x : ℝ} (hx : 8 ≤ x) :
    |roundedTail c x - integratedTail x| / Real.sqrt x ≤ windowMajorant x := by
  calc
    _ ≤ ((4 / 3 : ℝ) * countErrorConstant * x ^ (-3 / 4 : ℝ)) / Real.sqrt x :=
      div_le_div_of_nonneg_right (roundedTail_error hround hx) (Real.sqrt_nonneg x)
    _ = _ := by
      rw [windowMajorant, mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub (pos_of_eight_le hx),
        show (-3 / 4 : ℝ) - 1 / 2 = -5 / 4 by norm_num]

private lemma continuousOn_tail {k : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hk : IntegrableOn k (Ioi A)) : ContinuousOn (fun x => ∫ t in Ioi x, k t) (uIcc A B) := by
  have hi : IntervalIntegrable k volume A B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).2 (hk.mono_set Ioc_subset_Ioi_self)
  have hcont : ContinuousOn (fun x => (∫ t in Ioi A, k t) - ∫ t in A..x, k t) (uIcc A B) :=
    continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
  apply hcont.congr
  intro x hx
  have hx' : x ∈ Icc A B := uIcc_of_le hAB ▸ hx
  change (∫ t in Ioi x, k t) = (∫ t in Ioi A, k t) - ∫ t in A..x, k t
  linarith only [intervalIntegral.integral_Ioi_sub_Ioi hk (mem_Icc.mp hx').1]

include hround in
private lemma window_discrepancy {A B : ℝ} (hA : 8 ≤ A) (hAB : A ≤ B)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφbound : ∀ u v, |φ u - φ v| ≤ |u - v|) :
    |(∫ x in A..B, φ (roundedTail c x) / Real.sqrt x) -
      (∫ x in A..B, φ (integratedTail x) / Real.sqrt x)| ≤ windowError := by
  have hsqrt (x : ℝ) (hx : x ∈ uIcc A B) : Real.sqrt x ≠ 0 := by
    have hx' : x ∈ Icc A B := uIcc_of_le hAB ▸ hx
    exact (Real.sqrt_pos.2 (pos_of_eight_le (hA.trans (mem_Icc.mp hx').1))).ne'
  have hroundCont : ContinuousOn (roundedTail c) (uIcc A B) :=
    continuousOn_tail hAB (integrableOn_roundedTailKernel hround hA)
  have hmodelCont : ContinuousOn integratedTail (uIcc A B) :=
    continuousOn_tail hAB (integrableOn_tailKernel (one_le_of_eight_le hA))
  have hi {q : ℝ → ℝ} (hq : ContinuousOn q (uIcc A B)) :
      IntervalIntegrable (fun x => φ (q x) / Real.sqrt x) volume A B :=
    ((hφ.comp_continuousOn' hq).div Real.continuous_sqrt.continuousOn hsqrt).intervalIntegrable
  have hsub : Ioc A B ⊆ Ioi (8 : ℝ) := fun _ hx => hA.trans_lt (mem_Ioc.mp hx).1
  rw [← intervalIntegral.integral_sub (hi hroundCont) (hi hmodelCont), intervalIntegral.integral_of_le hAB]
  calc
    _ ≤ ∫ x in Ioc A B, windowMajorant x := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (windowMajorant_integrable.mono_set hsub)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc A B) measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg x)]
      exact (div_le_div_of_nonneg_right (hφbound _ _) (Real.sqrt_nonneg x)).trans
        (weighted_tail_error hround (mem_Ioi.mp (hsub hx)).le)
    _ ≤ windowError := by
      refine setIntegral_mono_set windowMajorant_integrable ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (8 : ℝ)) measurableSet_Ioi] with x hx
      exact windowMajorant_nonneg (mem_Ioi.mp hx).le

include hround in
private lemma window_mass_errors {A B : ℝ} (hA : 8 ≤ A) (hAB : A ≤ B) :
    |roundedSignedMass c A B - signedMass A B| ≤ windowError ∧
      |roundedNegativeMass c A B - negativeMass A B| ≤ windowError := by
  have hneg : Continuous (fun u : ℝ => max (-u) 0) := continuous_id.neg.sup continuous_const
  refine ⟨window_discrepancy hround hA hAB continuous_id (fun _ _ => le_rfl),
    window_discrepancy hround hA hAB hneg ?_⟩
  intro u v
  calc
    _ ≤ |(-u) - (-v)| := abs_max_sub_max_le_abs _ _ _
    _ = |u - v| := by rw [neg_sub_neg, abs_sub_comm]

include hround in
private lemma roundedNegativeMass_power_window {b : ℝ} (hb : 1 < b) :
    ∀ᶠ Y : ℝ in atTop, (1 / 4 : ℝ) * Y ^ (b / 6) ≤ roundedNegativeMass c Y (Y ^ b) := by
  have hlarge : ∀ᶠ Y : ℝ in atTop, 4 * windowError ≤ Y ^ (b / 6) :=
    (tendsto_rpow_atTop (by linarith only [hb] : 0 < b / 6)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (8 : ℝ), negativeMass_power_window hb, hlarge] with Y hY hbase hlargeY
  have hwindow : Y ≤ Y ^ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_of_eight_le hY) hb.le
  have hdiff := (abs_le.mp (window_mass_errors hround hY hwindow).2).1
  linarith only [hbase, hlargeY, hdiff]

end RoundingError

/-- A binary log-weighted integer count with its actual tail and simultaneous window bounds. -/
theorem roundedWindowObstruction :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, c n = 0 ∨ c n = 1) ∧
      (∀ n ≤ 8, c n = 0) ∧
      (∀ n : ℕ, logCount c ((n + 1 : ℕ) : ℝ) - logCount c (n : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) * c (n + 1)) ∧
      (∀ x : ℝ, 8 ≤ x → |logCount c x - count x| ≤ |count 8| + 4 * Real.log x ∧
        IntegrableOn (roundedTailKernel c) (Ioi x)) ∧
      Tendsto (fun x : ℝ => logCount c x / x) atTop (𝓝 1) ∧
      (∀ A B : ℝ, 8 ≤ A → A ≤ B →
        |roundedSignedMass c A B + 2 * Real.log (B / A)| ≤ C ∧
        (3 / 2 : ℝ) * (B ^ (1 / 6 : ℝ) - A ^ (1 / 6 : ℝ)) - C ≤ roundedNegativeMass c A B) ∧
      (∀ b : ℝ, 1 < b → ∀ᶠ Y : ℝ in atTop,
        (1 / 4 : ℝ) * Y ^ (b / 6) ≤ roundedNegativeMass c Y (Y ^ b)) := by
  obtain ⟨c, hc, hzero, hround⟩ := exists_binary_log_count (F := count) (f := countSlope)
    (fun _ ht => hasDerivAt_count (pos_of_eight_le ht)) continuousOn_countSlope density_bounds
  refine ⟨c, windowError + 12, by linarith only [windowError_nonneg], hc, hzero, logCount_jump c,
    fun x hx => ⟨hround x hx, integrableOn_roundedTailKernel hround hx⟩,
    rounded_count_pnt hround, ?_, fun _ hb => roundedNegativeMass_power_window hround hb⟩
  intro A B hA hAB
  obtain ⟨hs, hn⟩ := window_mass_errors hround hA hAB
  constructor
  · have hmodel := signedMass_bound (one_le_of_eight_le hA) hAB
    calc
      _ = |(roundedSignedMass c A B - signedMass A B) + (signedMass A B + 2 * Real.log (B / A))| := by
        congr 1 <;> ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs hmodel)
  · have hmodel := negativeMass_ge (one_le_of_eight_le hA) hAB
    change (3 / 2 : ℝ) * (B ^ (1 / 6 : ℝ) - A ^ (1 / 6 : ℝ)) - 15 / 2 ≤ negativeMass A B at hmodel
    linarith only [hmodel, (abs_le.mp hn).1]

end DraftRoundedWindowObstruction

end

#print axioms DraftRoundedWindowObstruction.roundedWindowObstruction
