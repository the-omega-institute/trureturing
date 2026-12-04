/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual Poisson trace has the first two prime responses at every positive width. -/

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelGlobalStrictPositivity
import D5.S3.Zeros.GRH
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! The full Poisson cosine trace at positive width has two prime ramps below `log 4`.
The comparison with width `1 / 2` gives a differential equation for the smooth background. -/

set_option autoImplicit false

noncomputable section
open Real
open scoped ContDiff

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
variable {ι : Type*} (frequency : ι → ℝ)

private def baseWeight (i : ι) : ℝ := 1 / (1/4 + frequency i ^ 2)
private def correctionWeight (r : ℝ) (i : ι) : ℝ :=
  (1/4-r) / ((r + frequency i ^ 2) * (1/4 + frequency i ^ 2))

private theorem sq_bound {r : ℝ} (hr : 0 < r) (i : ι) :
    |correctionWeight frequency r i * frequency i ^ 2| ≤
      |1/4-r| * baseWeight frequency i := by
  let s := frequency i ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  have hrs : 0 < r+s := add_pos_of_pos_of_nonneg hr hs
  have hbase : 0 < 1/4+s := add_pos_of_pos_of_nonneg (by norm_num) hs
  change |(1/4-r) / ((r+s)*(1/4+s)) * s| ≤ |1/4-r| * (1/(1/4+s))
  have hrewrite : (1/4-r) / ((r+s)*(1/4+s)) * s =
      ((1/4-r) / (1/4+s)) * (s/(r+s)) := by
    field_simp [hrs.ne', hbase.ne']
  rw [hrewrite, abs_mul, abs_div, abs_div, abs_of_nonneg hs,
    abs_of_pos hrs, abs_of_pos hbase]
  have hf : s/(r+s) ≤ 1 := (div_le_one hrs).2 (by linarith)
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_of_le_one_right (div_nonneg (abs_nonneg (1/4-r)) hbase.le) hf

private theorem zero_bound {r : ℝ} (hr : 0 < r) (i : ι) :
    |correctionWeight frequency r i| ≤ (|1/4-r|/r) * baseWeight frequency i := by
  have hs : 0 ≤ frequency i ^ 2 := sq_nonneg _
  have hrs : 0 < r+frequency i ^ 2 := add_pos_of_pos_of_nonneg hr hs
  have hbase : 0 < 1/4+frequency i ^ 2 := add_pos_of_pos_of_nonneg (by norm_num) hs
  have hc : correctionWeight frequency r i =
      ((1/4-r) / (r + frequency i ^ 2)) * baseWeight frequency i := by
    unfold correctionWeight baseWeight
    rw [div_mul_div_comm, mul_one]
  have hw : 0 ≤ baseWeight frequency i := one_div_nonneg.mpr hbase.le
  rw [hc, abs_mul, abs_of_nonneg hw, abs_div, abs_of_pos hrs]
  refine mul_le_mul_of_nonneg_right ?_ hw
  exact div_le_div_of_nonneg_left (abs_nonneg _) hr (by linarith)

private theorem linear_bound {r : ℝ} (hr : 0 < r) (i : ι) :
    |correctionWeight frequency r i * frequency i| ≤
      (|1/4-r|/r + |1/4-r|) * baseWeight frequency i := by
  have hw : |frequency i| ≤ 1+frequency i ^ 2 := by
    nlinarith [sq_nonneg (|frequency i| - 1), sq_abs (frequency i)]
  calc
    |correctionWeight frequency r i * frequency i| ≤
        |correctionWeight frequency r i| * (1+frequency i ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = |correctionWeight frequency r i| +
          |correctionWeight frequency r i * frequency i ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (frequency i))]
      ring
    _ ≤ (|1/4-r|/r + |1/4-r|) * baseWeight frequency i := by
      rw [add_mul]
      exact add_le_add (zero_bound frequency hr i) (sq_bound frequency hr i)

private def correction (r t : ℝ) : ℝ :=
  ∑' i, correctionWeight frequency r i * cos (frequency i * t)
private def first (r t : ℝ) : ℝ :=
  ∑' i, -(correctionWeight frequency r i * frequency i) * sin (frequency i * t)
private def second (r t : ℝ) : ℝ :=
  ∑' i, -(correctionWeight frequency r i * frequency i ^ 2) * cos (frequency i * t)

private theorem correction_derivative {r : ℝ} (hr : 0 < r)
    (hW : Summable (baseWeight frequency)) (t : ℝ) :
    HasDerivAt (correction frequency r) (first frequency r t) t := by
  refine hasDerivAt_tsum (g := fun i y => correctionWeight frequency r i * cos (frequency i * y))
    (g' := fun i y => -(correctionWeight frequency r i * frequency i) * sin (frequency i * y))
    (y₀ := 0) (hW.mul_left (|1/4-r|/r + |1/4-r|)) ?_ ?_ ?_ t
  · intro i y
    convert (((hasDerivAt_id y).const_mul (frequency i)).cos.const_mul
      (correctionWeight frequency r i)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  · intro i y
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    calc
      _ ≤ |correctionWeight frequency r i * frequency i| :=
        mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      _ ≤ _ := linear_bound frequency hr i
  · simp only [mul_zero, cos_zero, mul_one]
    apply (hW.mul_left (|1/4-r|/r)).of_norm_bounded
    intro i
    simpa only [Real.norm_eq_abs] using zero_bound frequency hr i

private theorem first_derivative {r : ℝ} (hr : 0 < r)
    (hW : Summable (baseWeight frequency)) (t : ℝ) :
    HasDerivAt (first frequency r) (second frequency r t) t := by
  refine hasDerivAt_tsum
    (g := fun i y => -(correctionWeight frequency r i * frequency i) * sin (frequency i * y))
    (g' := fun i y => -(correctionWeight frequency r i * frequency i ^ 2) * cos (frequency i * y))
    (y₀ := 0) (hW.mul_left |1/4-r|) ?_ ?_ ?_ t
  · intro i y
    convert (((hasDerivAt_id y).const_mul (frequency i)).sin.const_mul
      (-(correctionWeight frequency r i * frequency i))) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  · intro i y
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    calc
      _ ≤ |correctionWeight frequency r i * frequency i ^ 2| :=
        mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      _ ≤ _ := sq_bound frequency hr i
  · simp only [mul_zero, sin_zero, summable_zero]

private theorem correction_eq_ode {r : ℝ} (hr : 0 < r)
    (hW : Summable (baseWeight frequency)) (t : ℝ) :
    second frequency r t - r * correction frequency r t =
      (r-1/4) * ∑' i, baseWeight frequency i * cos (frequency i * t) := by
  have hs₀ : Summable fun i => correctionWeight frequency r i * cos (frequency i * t) := by
    apply (hW.mul_left (|1/4-r|/r)).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (zero_bound frequency hr i)
  have hs₂ : Summable fun i =>
      -(correctionWeight frequency r i * frequency i ^ 2) * cos (frequency i * t) := by
    apply (hW.mul_left |1/4-r|).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (sq_bound frequency hr i)
  rw [second, correction, ← tsum_mul_left, ← hs₂.tsum_sub (hs₀.mul_left r), ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  unfold correctionWeight baseWeight
  have hrs : 0 < r+frequency i ^ 2 := add_pos_of_pos_of_nonneg hr (sq_nonneg _)
  have hbase : (0 : ℝ) < 1/4+frequency i ^ 2 := by positivity
  field_simp [hrs.ne', hbase.ne']
  ring


private theorem correction_contDiff_two {r : ℝ} (hr : 0 < r)
    (hW : Summable (baseWeight frequency)) :
    ContDiff ℝ 2 (correction frequency r) := by
  have hderiv : deriv (correction frequency r) = first frequency r := by
    funext t
    exact (correction_derivative frequency hr hW t).deriv
  have hderiv₁ : deriv (first frequency r) = second frequency r := by
    funext t
    exact (first_derivative frequency hr hW t).deriv
  have hsecond : Continuous (second frequency r) := by
    refine continuous_tsum
      (f := fun i t => -(correctionWeight frequency r i * frequency i ^ 2) * cos (frequency i * t))
      (fun i => by fun_prop) (hW.mul_left |1/4-r|) ?_
    intro i t
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (sq_bound frequency hr i)
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num, contDiff_succ_iff_deriv, hderiv]
  refine ⟨fun t => (correction_derivative frequency hr hW t).differentiableAt,
    by simp, contDiff_one_iff_deriv.mpr ?_⟩
  exact ⟨fun t => (first_derivative frequency hr hW t).differentiableAt,
    hderiv₁ ▸ hsecond⟩

open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualZero)
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity (K)

private def actualFrequency (i : ℕ) : ℝ := (actualZero i).im

variable (hBase : ∀ t : ℝ,
  HasSum (fun i : ℕ => baseWeight actualFrequency i * cos (actualFrequency i * t)) (K t))

include hBase

private theorem actualBase_summable : Summable (baseWeight actualFrequency) := by
  simpa only [mul_zero, cos_zero, mul_one] using (hBase 0).summable

omit hBase in
private def actualTraceSquare (r t : ℝ) : ℝ :=
  ∑' i : ℕ, (1/(r+actualFrequency i ^ 2)) * cos (actualFrequency i * t)

private theorem actualTrace_eq {r : ℝ} (hr : 0 < r) (t : ℝ) :
    actualTraceSquare r t = K t + correction actualFrequency r t := by
  have hs₀ : Summable fun i => correctionWeight actualFrequency r i *
      cos (actualFrequency i * t) := by
    apply ((actualBase_summable hBase).mul_left (|1/4-r|/r)).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (zero_bound actualFrequency hr i)
  rw [actualTraceSquare, correction, ← (hBase t).tsum_eq,
    ← (hBase t).summable.tsum_add hs₀]
  refine tsum_congr fun i => ?_
  unfold correctionWeight baseWeight
  have hrs : 0 < r+actualFrequency i ^ 2 := add_pos_of_pos_of_nonneg hr (sq_nonneg _)
  have hbase : (0 : ℝ) < 1/4+actualFrequency i ^ 2 := by positivity
  field_simp [hrs.ne', hbase.ne']
  ring

private theorem actualCorrection_resolvent {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (deriv (correction actualFrequency r))
      (r * correction actualFrequency r t + (r-1/4) * K t) t := by
  have hderiv : deriv (correction actualFrequency r) = first actualFrequency r := by
    funext t
    exact (correction_derivative actualFrequency hr (actualBase_summable hBase) t).deriv
  rw [hderiv]
  have hode := correction_eq_ode actualFrequency hr (actualBase_summable hBase) t
  rw [(hBase t).tsum_eq] at hode
  convert first_derivative actualFrequency hr (actualBase_summable hBase) t using 1
  linarith


omit hBase

open Set Filter
open scoped Topology

private theorem hasDerivAt_comp_clamp {f f₁ : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f₁ s) s) (h₀ : f₁ 0 = 0) (t : ℝ) :
    HasDerivAt (fun v => f (max 0 v)) (f₁ (max 0 t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, h₀]
    apply (hasDerivAt_const t (f 0)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with v hv
    rw [max_eq_left hv.le]
  · rw [max_self, h₀]
    have hleft : HasDerivWithinAt (fun v => f (max 0 v)) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (f 0)).hasDerivWithinAt.congr_of_mem
      · intro v hv
        rw [max_eq_left hv]
      · exact mem_Iic.mpr le_rfl
    have hright : HasDerivWithinAt (fun v => f (max 0 v)) 0 (Ici 0) 0 := by
      have hh := hf 0
      rw [h₀] at hh
      apply hh.hasDerivWithinAt.congr_of_mem
      · intro v hv
        rw [max_eq_right hv]
      · exact mem_Ici.mpr le_rfl
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [max_eq_right ht.le]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with v hv
    rw [max_eq_right hv.le]

private theorem contDiff_two_comp_clamp {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f₁ s) s) (hf₁ : ∀ s, HasDerivAt f₁ (f₂ s) s)
    (h₀ : f₁ 0 = 0) (h₁ : f₂ 0 = 0) (hc : Continuous f₂) :
    ContDiff ℝ 2 (fun v => f (max 0 v)) := by
  have hd : deriv (fun v => f (max 0 v)) = fun v => f₁ (max 0 v) := by
    funext v
    exact (hasDerivAt_comp_clamp hf h₀ v).deriv
  have hd₁ : deriv (fun v => f₁ (max 0 v)) = fun v => f₂ (max 0 v) := by
    funext v
    exact (hasDerivAt_comp_clamp hf₁ h₁ v).deriv
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num, contDiff_succ_iff_deriv, hd]
  refine ⟨fun t => (hasDerivAt_comp_clamp hf h₀ t).differentiableAt,
    by simp, contDiff_one_iff_deriv.mpr ?_⟩
  exact ⟨fun t => (hasDerivAt_comp_clamp hf₁ h₁ t).differentiableAt,
    hd₁ ▸ hc.comp (continuous_const.max continuous_id)⟩

/-- The causal hyperbolic response with unit derivative jump at its activation lag. -/
def clippedRamp (η ℓ t : ℝ) : ℝ := sinh (η * max 0 (t - ℓ)) / η

private theorem rampCorrection_contDiff_two {η : ℝ} (hη : 0 < η) (ℓ : ℝ) :
    ContDiff ℝ 2 (fun t => clippedRamp η ℓ t - clippedRamp (1/2) ℓ t) := by
  let f (u : ℝ) := sinh (η*u)/η - sinh (u/2)/(1/2)
  let f₁ (u : ℝ) := cosh (η*u) - cosh (u/2)
  let f₂ (u : ℝ) := η*sinh (η*u) - sinh (u/2)/2
  have hf (u : ℝ) : HasDerivAt f (f₁ u) u := by
    convert ((((hasDerivAt_id u).const_mul η).sinh.div_const η).sub
      (((hasDerivAt_id u).div_const 2).sinh.div_const (1/2))) using 1
    · rfl
    · dsimp [f₁]
      simp only [mul_one, mul_div_cancel_right₀ _ hη.ne']
      ring
  have hf₁ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    convert (((hasDerivAt_id u).const_mul η).cosh.sub
      ((hasDerivAt_id u).div_const 2).cosh) using 1
    · rfl
    · simp only [f₂, id_eq, mul_one]
      ring
  have hc : ContDiff ℝ 2 (fun v => f (max 0 v)) :=
    contDiff_two_comp_clamp hf hf₁ (by simp [f₁]) (by simp [f₂]) (by unfold f₂; fun_prop)
  have hshift : ContDiff ℝ 2 (fun t : ℝ => t-ℓ) := contDiff_id.sub contDiff_const
  convert hc.comp hshift using 1
  funext t
  simp only [clippedRamp, Function.comp_apply, f, div_eq_mul_inv, one_mul]
  rw [mul_comm ((2 : ℝ)⁻¹) (max 0 (t - ℓ))]



private theorem baselineRamp_formula {p : ℝ} (hp : 0 < p) (t : ℝ) :
    exp (-t/2) * max 0 (exp t / p - 1) =
      (1 / sqrt p) * clippedRamp (1/2) (log p) t := by
  by_cases ht : t ≤ log p
  · have hex : exp t ≤ p := by simpa only [exp_log hp] using exp_le_exp.mpr ht
    rw [max_eq_left (sub_nonpos.mpr ((div_le_one hp).mpr hex))]
    simp [clippedRamp, max_eq_left (sub_nonpos.mpr ht)]
  · have ht' := (lt_of_not_ge ht).le
    have hex : p ≤ exp t := by simpa only [exp_log hp] using exp_le_exp.mpr ht'
    rw [max_eq_right (sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by simpa using hex)))]
    unfold clippedRamp
    rw [max_eq_right (sub_nonneg.mpr ht'), sinh_eq]
    let A := exp (t/2)
    let B := exp (log p / 2)
    have hA : 0 < A := exp_pos _
    have hB : 0 < B := exp_pos _
    have hAsq : exp t = A*A := by
      rw [← exp_add, show t/2 + t/2 = t by ring]
    have hBsq : p = B*B := by
      rw [← exp_add, show log p/2 + log p/2 = log p by ring, exp_log hp]
    have hroot : sqrt p = B := by rw [hBsq, ← sq, sqrt_sq_eq_abs, abs_of_pos hB]
    have hneg : exp (-t/2) = A⁻¹ := by
      rw [show -t/2 = -(t/2) by ring, exp_neg]
    have hpos : exp (1/2 * (t - log p)) = A/B := by
      rw [show (1/2 : ℝ) * (t-log p) = t/2-log p/2 by ring, exp_sub]
    have hneg' : exp (-(1/2 * (t - log p))) = B/A := by
      rw [show -((1/2 : ℝ) * (t-log p)) = log p/2-t/2 by ring, exp_sub]
    rw [hroot, hneg, hpos, hneg', hAsq, hBsq]
    field_simp [hA.ne', hB.ne']


open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity (K trivialT_derivative)

private def primeWeight (p : ℕ) := ArithmeticFunction.vonMangoldt p / sqrt p

private def arithmeticBackground (t : ℝ) : ℝ :=
  exp (-t/2) * (-(exp t * t) +
    (1 + eulerMascheroniConstant) * exp t - log (2 * π) + trivialT t)

private theorem arithmeticBackground_smooth :
    ContDiffOn ℝ ∞ arithmeticBackground (Ioi 0) := by
  have hlog : ContDiffOn ℝ ∞ (fun t => log (1 - exp (-(2*t))) / 2) (Ioi 0) := by
    have h₀ : ContDiff ℝ ∞ (fun t : ℝ => 1 - exp (-(2*t))) := by fun_prop
    refine (h₀.contDiffOn.log ?_).div_const 2
    intro t ht
    change 0 < t at ht
    exact sub_ne_zero.mpr ((exp_lt_one_iff.mpr (by linarith : -(2*t) < 0)).ne')
  have htrivial : ContDiffOn ℝ ∞ trivialT (Ioi 0) := by
    have hDiff : DifferentiableOn ℝ trivialT (Ioi 0) := fun t ht =>
      (trivialT_derivative ht).differentiableAt.differentiableWithinAt
    refine contDiffOn_infty.mpr ?_
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hDiff.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨hDiff, by simp, ?_⟩
      refine (ih.add (hlog.of_le (by simp))).congr ?_
      intro t ht
      exact (trivialT_derivative ht).deriv
  unfold arithmeticBackground
  fun_prop

private theorem arithmetic_repr {t : ℝ} (ht : 0 < t) (h4 : t < log 4) :
    K t = arithmeticBackground t +
      primeWeight 2 * clippedRamp (1/2) (log 2) t +
      primeWeight 3 * clippedRamp (1/2) (log 3) t := by
  have hex : exp t < (4 : ℕ) := by
    norm_cast
    simpa only [exp_log (by norm_num : (0 : ℝ) < 4)] using exp_lt_exp.mpr h4
  rw [K, abs_of_pos ht, U_eq_complete_ramps (exp_nonneg t),
    mangoldtPart_eq_range (exp_nonneg t) hex, log_exp]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : mangoldtRamp 0 (exp t) = 0 := by simp [mangoldtRamp]
  have h1 : mangoldtRamp 1 (exp t) = 0 := by simp [mangoldtRamp]
  have hpiece (p : ℕ) (hp : 0 < p) :
      exp (-t/2) * mangoldtRamp p (exp t) =
        primeWeight p * clippedRamp (1/2) (log p) t := by
    have hpℝ : (0 : ℝ) < p := by exact_mod_cast hp
    rw [mangoldtRamp, max_comm (exp t / (p : ℝ) - 1), ← mul_left_comm,
      baselineRamp_formula hpℝ, primeWeight]
    ring
  simp only [h0, h1, zero_add]
  unfold arithmeticBackground
  have h2 := hpiece 2 (by decide)
  have h3 := hpiece 3 (by decide)
  push_cast at h2 h3
  rw [← h2, ← h3]
  ring


private theorem rampCorrection_resolvent {η : ℝ} (hη : 0 < η) (ℓ t : ℝ) :
    HasDerivAt (deriv (fun u => clippedRamp η ℓ u - clippedRamp (1/2) ℓ u))
      (η^2 * (clippedRamp η ℓ t - clippedRamp (1/2) ℓ t) +
        (η^2-1/4) * clippedRamp (1/2) ℓ t) t := by
  let f (u : ℝ) := sinh (η*u)/η - sinh (u/2)/(1/2)
  let f₁ (u : ℝ) := cosh (η*u) - cosh (u/2)
  let f₂ (u : ℝ) := η*sinh (η*u) - sinh (u/2)/2
  have hf (u : ℝ) : HasDerivAt f (f₁ u) u := by
    convert ((((hasDerivAt_id u).const_mul η).sinh.div_const η).sub
      (((hasDerivAt_id u).div_const 2).sinh.div_const (1/2))) using 1
    · rfl
    · dsimp [f₁]
      simp only [mul_one, mul_div_cancel_right₀ _ hη.ne']
      ring
  have hf₁ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    convert (((hasDerivAt_id u).const_mul η).cosh.sub
      ((hasDerivAt_id u).div_const 2).cosh) using 1
    · rfl
    · simp only [f₂, id_eq, mul_one]
      ring
  have bmatch : (fun t => clippedRamp η ℓ t - clippedRamp (1/2) ℓ t) =
        (fun t => f (max 0 (t-ℓ))) := by
    funext t
    simp only [clippedRamp, f, div_eq_mul_inv, one_mul]
    rw [mul_comm ((2 : ℝ)⁻¹) (max 0 (t - ℓ))]
  have hderiv : deriv (fun u => clippedRamp η ℓ u - clippedRamp (1/2) ℓ u) =
        fun u => f₁ (max 0 (u-ℓ)) := by
    rw [bmatch]
    funext u
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((hasDerivAt_comp_clamp hf (by simp [f₁]) (u-ℓ)).comp u
        ((hasDerivAt_id u).sub_const ℓ)).deriv
  rw [hderiv]
  have hterm : HasDerivAt (fun u => f₁ (max 0 (u-ℓ))) (f₂ (max 0 (t-ℓ))) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_comp_clamp hf₁ (by simp [f₂]) (t-ℓ)).comp t
        ((hasDerivAt_id t).sub_const ℓ)
  convert hterm using 1
  have hb : clippedRamp η ℓ t - clippedRamp (1/2) ℓ t = f (max 0 (t-ℓ)) :=
    congrFun bmatch t
  rw [hb]
  unfold clippedRamp f f₂
  rw [show (1/2 : ℝ) * max 0 (t-ℓ) = max 0 (t-ℓ)/2 by ring]
  field_simp [hη.ne']
  ring

private theorem smooth_of_resolvent {u F : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    {r : ℝ} (h : ContDiffOn ℝ 2 u s) (hF : ContDiffOn ℝ ∞ F s)
    (heq : EqOn (deriv (deriv u)) (fun t => r*u t+F t) s) :
    ContDiffOn ℝ ∞ u s := by
  have hDiff₀ := h.differentiableOn (by norm_num)
  have hDiff₁ : DifferentiableOn ℝ (deriv u) s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs] at h
    exact h.2.2.differentiableOn (by norm_num)
  have improve (n : ℕ) (hn : ContDiffOn ℝ n u s) :
      ContDiffOn ℝ ((n : ℕ∞ω)+1+1) u s := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hDiff₀, by simp, ?_⟩
    rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hDiff₁, by simp, ?_⟩
    exact ((contDiffOn_const.mul hn).add (hF.of_le (by simp))).congr heq
  have heven (n : ℕ) : ContDiffOn ℝ (↑(n + n) : ℕ∞ω) u s := by
    induction n with
    | zero =>
      simpa only [Nat.zero_add, Nat.cast_zero] using
        h.of_le (show (0 : ℕ∞ω) ≤ 2 by norm_num)
    | succ n ih =>
      have hadd : n.succ + n.succ = (n+n)+1+1 := by omega
      rw [hadd, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact improve (n+n) ih
  refine contDiffOn_infty.mpr fun n => (heven n).of_le ?_
  exact_mod_cast Nat.le_add_right n n

private theorem actualTrace_background_of_base
    (hBase : ∀ t : ℝ,
      HasSum (fun i : ℕ => baseWeight actualFrequency i * cos (actualFrequency i * t)) (K t))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ → ℝ, ContDiffOn ℝ ∞ B (Ioo 0 (log 4)) ∧
      ∀ t ∈ Ioo 0 (log 4), actualTraceSquare (η ^ 2) t =
        B t + primeWeight 2 * clippedRamp η (log 2) t +
        primeWeight 3 * clippedRamp η (log 3) t := by
  have hW : Summable (baseWeight actualFrequency) := by
    simpa only [mul_zero, cos_zero, mul_one] using (hBase 0).summable
  have hr : 0 < η ^ 2 := by positivity
  let B (t : ℝ) := arithmeticBackground t + correction actualFrequency (η ^ 2) t -
    primeWeight 2 * (clippedRamp η (log 2) t - clippedRamp (1/2) (log 2) t) -
    primeWeight 3 * (clippedRamp η (log 3) t - clippedRamp (1/2) (log 3) t)

  have hDiffB : ∀ u ∈ Ioo 0 (log 4), HasDerivAt B (deriv (arithmeticBackground) u +
      deriv (correction actualFrequency (η^2)) u -
      primeWeight 2 * deriv (fun v => clippedRamp η (log 2) v - clippedRamp (1/2) (log 2) v) u -
      primeWeight 3 * deriv (fun v => clippedRamp η (log 3) v - clippedRamp (1/2) (log 3) v) u)
      u := by
    intro u hu
    have hbg := ((arithmeticBackground_smooth.differentiableOn (by simp) u hu.1).differentiableAt
      (Ioi_mem_nhds hu.1)).hasDerivAt
    have hcor := ((correction_contDiff_two actualFrequency hr hW).differentiable
      (by norm_num) u).hasDerivAt
    have hRamp (v : ℝ) := ((rampCorrection_contDiff_two hη v).differentiable
      (by norm_num) u).hasDerivAt
    exact ((hbg.add hcor).sub ((hRamp (log 2)).const_mul _)).sub
      ((hRamp (log 3)).const_mul _)
  have hBgFirst : ContDiffOn ℝ ∞ (deriv arithmeticBackground) (Ioi 0) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 arithmeticBackground_smooth |>.2
  have hBgSecond : ContDiffOn ℝ ∞ (deriv (deriv arithmeticBackground)) (Ioi 0) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hBgFirst |>.2
  have hBForce : ContDiffOn ℝ ∞ (fun u => deriv (deriv arithmeticBackground) u -
      arithmeticBackground u / 4) (Ioo 0 (log 4)) :=
    (hBgSecond.sub (arithmeticBackground_smooth.div_const 4)).mono Ioo_subset_Ioi_self
  have hB₂ : ContDiffOn ℝ 2 B (Ioo 0 (log 4)) := by
    have hA : ContDiffOn ℝ 2 arithmeticBackground (Ioo 0 (log 4)) :=
      (arithmeticBackground_smooth.of_le (by simp)).mono Ioo_subset_Ioi_self
    unfold B
    exact ((hA.add (correction_contDiff_two actualFrequency hr hW).contDiffOn).sub
      (contDiff_const.mul (rampCorrection_contDiff_two hη (log 2))).contDiffOn).sub
      (contDiff_const.mul (rampCorrection_contDiff_two hη (log 3))).contDiffOn
  have hBODE : EqOn (deriv (deriv B)) (fun u => η^2 * B u +
      (deriv (deriv arithmeticBackground) u - arithmeticBackground u / 4))
      (Ioo 0 (log 4)) := by
    intro t ht
    have hbg := ((hBgFirst.differentiableOn (by simp) t ht.1).differentiableAt
      (Ioi_mem_nhds ht.1)).hasDerivAt
    have hcor := actualCorrection_resolvent hBase hr t
    have hRamp₂ := rampCorrection_resolvent hη (log 2) t
    have hRamp₃ := rampCorrection_resolvent hη (log 3) t
    have hd := ((hbg.add hcor).sub (hRamp₂.const_mul (primeWeight 2))).sub
      (hRamp₃.const_mul (primeWeight 3))
    have hevent : deriv B =ᶠ[𝓝 t] (fun u => deriv arithmeticBackground u +
        deriv (correction actualFrequency (η^2)) u -
        primeWeight 2 * deriv (fun v => clippedRamp η (log 2) v - clippedRamp (1/2) (log 2) v) u -
        primeWeight 3 * deriv
          (fun v => clippedRamp η (log 3) v - clippedRamp (1/2) (log 3) v) u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (hDiffB u hu).deriv
    rw [(hd.congr_of_eventuallyEq hevent).deriv, arithmetic_repr ht.1 ht.2]
    dsimp only [B]
    ring
  refine ⟨B, smooth_of_resolvent isOpen_Ioo hB₂ hBForce hBODE, ?_⟩
  intro t ht
  rw [actualTrace_eq hBase hr t, arithmetic_repr ht.1 ht.2]
  dsimp only [B]
  ring

/-- The full cosine trace of the zeta zeros at Poisson width `η`, without the overall gain. -/
def actualTrace (η t : ℝ) : ℝ :=
  ∑' i : ℕ, (1/(η ^ 2 + (actualZero i).im ^ 2)) * cos ((actualZero i).im * t)

/-- Below the third prime-power threshold, the actual trace has precisely the
prime-two and prime-three causal ramps, with one smooth background. -/
theorem exists_background {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ → ℝ, ContDiffOn ℝ ∞ B (Ioo 0 (log 4)) ∧
      ∀ t ∈ Ioo 0 (log 4), actualTrace η t =
        B t + (log 2 / sqrt 2) * clippedRamp η (log 2) t +
        (log 3 / sqrt 3) * clippedRamp η (log 3) t := by
  have hBase (t : ℝ) :
      HasSum (fun i : ℕ => baseWeight actualFrequency i * cos (actualFrequency i*t)) (K t) :=
    Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis t)
  obtain ⟨B, hB, hEq⟩ := actualTrace_background_of_base hBase hη
  refine ⟨B, hB, fun t ht => ?_⟩
  have h2 : primeWeight 2 = log 2 / sqrt 2 := by
    simp [primeWeight, ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2)]
  have h3 : primeWeight 3 = log 3 / sqrt 3 := by
    simp [primeWeight, ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
  simpa only [actualTrace, actualTraceSquare, actualFrequency, h2, h3] using hEq t ht

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
