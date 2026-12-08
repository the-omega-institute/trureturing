/- GID: D5/S3/Analytic/Fourier/CauchyWindowShort
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyWindowShort
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Effective quartic expansion of the physical Cauchy-window norm. -/

import D5.S3.Analytic.Fourier.CauchyWindowOperator
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The short-window expansion follows from a rank-three expansion of the Cauchy kernel. -/

noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open D5.S3.Analytic.Fourier.ExponentialWindowComparison
open D5.S3.Analytic.Fourier.CauchyWindowOperator

namespace D5.S3.Analytic.Fourier.CauchyWindowShort

open private physicalOperator_norm from D5.S3.Analytic.Fourier.CauchyWindowOperator
open private window_l1_bound window_integrable windowKernel_integrable
  from D5.S3.Analytic.Fourier.ExponentialWindowComparison

private theorem ae_window : ∀ᵐ x ∂windowMeasure, x ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private theorem integral_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x, f x ∂windowMeasure) = (1 / 2 : ℝ) • ∫ x in -1..1, f x := by
  rw [windowMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

private theorem window_contIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f windowMeasure := by
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).smul_measure (by simp)

private theorem window_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) :
    (∫ x, f x ∂windowMeasure) = 0 := by
  rw [integral_window]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp_rw [hf] at h
  rw [intervalIntegral.integral_neg, neg_neg] at h
  rw [show (∫ x in (-1 : ℝ)..1, f x) = 0 by linarith, smul_zero]

private def coord (A x : ℝ) : ℝ := A * x / 2

private theorem coord_bound {A x : ℝ} (hA : 0 ≤ A) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |coord A x| ≤ A / 2 := by
  rw [coord, abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hx) hA) (by norm_num)

private theorem moment (A : ℝ) (n : ℕ) :
    (∫ x, coord A x ^ n ∂windowMeasure) =
      (A / 2) ^ n * ((1 : ℝ) - (-1) ^ (n + 1)) / (2 * (n + 1)) := by
  simp_rw [show ∀ x, coord A x = A / 2 * x by intro x; unfold coord; ring, mul_pow]
  rw [integral_window, intervalIntegral.integral_const_mul, integral_pow]
  simp only [smul_eq_mul, one_pow]
  field_simp

private def denom (t : ℝ) : ℂ := 1 - Complex.I * (t : ℂ)

private theorem denom_one_le (t : ℝ) : 1 ≤ ‖denom t‖ := by
  simpa [denom, Complex.mul_re] using Complex.abs_re_le_norm (denom t)

private theorem denom_ne (t : ℝ) : denom t ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (denom_one_le t)))

private theorem denom_sq (t : ℝ) : ‖denom t‖ ^ 2 = 1 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [denom, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private def feature (n : ℕ) (A x : ℝ) : ℂ :=
  (coord A x : ℂ) ^ n * (denom (coord A x))⁻¹ ^ (n + 1)

private theorem feature_cont (n : ℕ) (A : ℝ) : Continuous (feature n A) := by
  have hd : Continuous (fun x => (denom (coord A x))⁻¹) :=
    (by unfold denom coord; fun_prop : Continuous (fun x => denom (coord A x))).inv₀
      (fun x => denom_ne (coord A x))
  exact (by unfold coord; fun_prop : Continuous (fun x => (coord A x : ℂ))).pow n |>.mul
    (hd.pow (n + 1))

private theorem feature_sq (n : ℕ) (A x : ℝ) :
    ‖feature n A x‖ ^ 2 = coord A x ^ (2 * n) / (1 + coord A x ^ 2) ^ (n + 1) := by
  simp only [feature, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_inv,
    mul_pow, ← pow_mul]
  rw [Nat.mul_comm n 2, Nat.mul_comm (n + 1) 2, pow_mul _ 2 n,
    pow_mul _ 2 (n + 1), sq_abs, inv_pow, denom_sq, div_eq_mul_inv, pow_mul (coord A x) 2 n,
    inv_pow]

private theorem feature_mem (n : ℕ) (A : ℝ) : MemLp (feature n A) 2 windowMeasure := by
  rw [memLp_two_iff_integrable_sq_norm (feature_cont n A).aestronglyMeasurable]
  exact window_contIntegrable ((feature_cont n A).norm.pow 2)

private def vec (n : ℕ) (A : ℝ) : WindowL2 := (feature_mem n A).toLp (feature n A)

private theorem vec_ae (n : ℕ) (A : ℝ) : vec n A =ᵐ[windowMeasure] feature n A :=
  (feature_mem n A).coeFn_toLp

private theorem inner_vec (n m : ℕ) (A : ℝ) :
    ⟪vec n A, vec m A⟫_ℂ = ∫ x, conj (feature n A x) * feature m A x ∂windowMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae n A, vec_ae m A] with x hx hy
  rw [hx, hy]
  exact RCLike.inner_apply' _ _

private theorem norm_vec_sq (n : ℕ) (A : ℝ) :
    ‖vec n A‖ ^ 2 = ∫ x, coord A x ^ (2 * n) / (1 + coord A x ^ 2) ^ (n + 1)
      ∂windowMeasure := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_vec]
  have hi : Integrable (fun x => conj (feature n A x) * feature n A x) windowMeasure :=
    window_contIntegrable ((Complex.continuous_conj.comp (feature_cont n A)).mul (feature_cont n A))
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.conj_mul', ← Complex.ofReal_pow]
  change (↑(‖feature n A x‖ ^ 2) : ℂ).re = _
  rw [Complex.ofReal_re, feature_sq]

private theorem denom_inv (t : ℝ) :
    (denom t)⁻¹ = (1 + Complex.I * (t : ℂ)) / ((1 + t ^ 2 : ℝ) : ℂ) := by
  have h : (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * t) =
      ((1 + t ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -((t : ℂ) ^ 2) * Complex.I_sq
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [div_mul_eq_mul_div, mul_comm _ (denom t)]
  unfold denom
  rw [h, div_self]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private theorem feature_overlap (n : ℕ) (A x : ℝ) :
    conj (feature 0 A x) * feature n A x =
      (coord A x : ℂ) ^ n * (1 + Complex.I * (coord A x : ℂ)) ^ n /
        ((1 + coord A x ^ 2 : ℝ) : ℂ) ^ (n + 1) := by
  have h0 : feature 0 A x = (denom (coord A x))⁻¹ := by simp [feature]
  have hprod := Complex.conj_mul' ((denom (coord A x))⁻¹)
  rw [norm_inv, ← Complex.ofReal_pow, inv_pow, denom_sq, Complex.ofReal_inv] at hprod
  rw [h0]
  conv_lhs => enter [2]; unfold feature
  rw [pow_succ]
  calc
    _ = (conj ((denom (coord A x))⁻¹) * (denom (coord A x))⁻¹) *
        ((coord A x : ℂ) ^ n * ((denom (coord A x))⁻¹) ^ n) := by ring
    _ = _ := by rw [hprod, denom_inv, div_pow, pow_succ]; ring

private def overlapOne (A x : ℝ) : ℝ :=
  coord A x ^ 2 / (1 + coord A x ^ 2) ^ 2

private def overlapTwo (A x : ℝ) : ℝ :=
  (coord A x ^ 2 - coord A x ^ 4) / (1 + coord A x ^ 2) ^ 3

private theorem overlapOne_coord (A x : ℝ) :
    conj (feature 0 A x) * feature 1 A x =
      ⟨coord A x / (1 + coord A x ^ 2) ^ 2, overlapOne A x⟩ := by
  rw [feature_overlap]
  norm_num only [pow_one, Nat.reduceAdd, ← Complex.ofReal_pow]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp [Complex.mul_re]
  · rw [Complex.div_ofReal_im]
    simp [overlapOne, Complex.mul_im, pow_two]

private theorem overlapTwo_coord (A x : ℝ) :
    conj (feature 0 A x) * feature 2 A x =
      ⟨overlapTwo A x, 2 * coord A x ^ 3 / (1 + coord A x ^ 2) ^ 3⟩ := by
  rw [feature_overlap]
  norm_num only [Nat.reduceAdd, ← Complex.ofReal_pow]
  apply Complex.ext <;>
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, pow_two, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;>
    simp only [overlapTwo, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul] <;> ring

private theorem overlapOne_inner (A : ℝ) :
    ⟪vec 0 A, vec 1 A⟫_ℂ = (∫ x, overlapOne A x ∂windowMeasure : ℝ) * Complex.I := by
  have hi : Integrable (fun x => conj (feature 0 A x) * feature 1 A x) windowMeasure :=
    window_contIntegrable ((Complex.continuous_conj.comp (feature_cont 0 A)).mul (feature_cont 1 A))
  rw [inner_vec]
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re hi]
    simp_rw [overlapOne_coord]
    change (∫ x, coord A x / (1 + coord A x ^ 2) ^ 2 ∂windowMeasure) = _
    rw [window_odd (fun x => by simp [coord, mul_neg, neg_div])]
    simp [Complex.mul_re]
  · rw [← RCLike.im_to_complex, ← integral_im hi]
    simp [overlapOne_coord, Complex.mul_im]

private theorem overlapTwo_inner (A : ℝ) :
    ⟪vec 0 A, vec 2 A⟫_ℂ = (∫ x, overlapTwo A x ∂windowMeasure : ℝ) := by
  have hi : Integrable (fun x => conj (feature 0 A x) * feature 2 A x) windowMeasure :=
    window_contIntegrable ((Complex.continuous_conj.comp (feature_cont 0 A)).mul (feature_cont 2 A))
  rw [inner_vec]
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re hi]
    simp [overlapTwo_coord]
  · rw [← RCLike.im_to_complex, ← integral_im hi]
    simp_rw [overlapTwo_coord]
    change (∫ x, 2 * coord A x ^ 3 / (1 + coord A x ^ 2) ^ 3 ∂windowMeasure) = 0
    exact window_odd (fun x => by simp only [coord, mul_neg, neg_div]; ring)

private theorem kernel_tail {A : ℝ} (hA : 0 ≤ A) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖windowKernel A x y - (feature 0 A x * conj (feature 0 A y) +
      feature 1 A x * conj (feature 1 A y) +
      feature 2 A x * conj (feature 2 A y))‖ ≤ A ^ 6 / 64 := by
  let t := coord A x
  let u := coord A y
  let d := denom t * conj (denom u)
  let q : ℂ := (t : ℂ) * (u : ℂ)
  have hd : d ≠ 0 := mul_ne_zero (denom_ne t) ((map_ne_zero (starRingEnd ℂ)).2 (denom_ne u))
  have hdq : d - q = denom (t - u) := by
    dsimp [d, q, denom]
    simp only [map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_sub]
    linear_combination -((t : ℂ) * (u : ℂ)) * Complex.I_sq
  have hk : windowKernel A x y = (d - q)⁻¹ := by
    rw [hdq]
    rw [windowKernel, denom, show t - u = A * (x - y) / 2 by unfold t u coord; ring]
  have hfeature (n : ℕ) : feature n A x * conj (feature n A y) =
      d⁻¹ * (q * d⁻¹) ^ n := by
    simp only [feature, map_mul, map_pow, map_inv₀, Complex.conj_ofReal, pow_succ _ n,
      d, q, mul_inv, mul_pow]
    dsimp [t, u]
    ring
  have hr : (d - q)⁻¹ - (d⁻¹ * (q * d⁻¹) ^ 0 + d⁻¹ * (q * d⁻¹) ^ 1 +
      d⁻¹ * (q * d⁻¹) ^ 2) = (d - q)⁻¹ * (q * d⁻¹) ^ 3 := by
    field_simp [hd, show d - q ≠ 0 by rw [hdq]; exact denom_ne _]
    ring
  rw [hk, hfeature, hfeature, hfeature, hr, hdq, norm_mul, norm_pow, norm_mul, norm_inv,
    norm_inv]
  have h₁ : ‖denom (t - u)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (denom_one_le _)
  have h₂ : ‖d‖⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [show ‖d‖ = ‖denom t‖ * ‖denom u‖ by simp [d]]
    exact one_le_mul_of_one_le_of_one_le (denom_one_le _) (denom_one_le _)
  have hq : ‖q‖ ≤ (A / 2) ^ 2 := by
    rw [show ‖q‖ = |t| * |u| by simp [q, Real.norm_eq_abs], pow_two]
    exact mul_le_mul (coord_bound hA hx) (coord_bound hA hy) (abs_nonneg _) (by positivity)
  calc
    _ ≤ ‖q‖ ^ 3 := by
      exact (mul_le_of_le_one_left (by positivity) h₁).trans
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) h₂) _)
    _ ≤ ((A / 2) ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hq _
    _ = _ := by ring

private def truncation (A : ℝ) : WindowL2 →L[ℂ] WindowL2 :=
  rankOne ℂ (vec 0 A) (vec 0 A) + rankOne ℂ (vec 1 A) (vec 1 A) +
    rankOne ℂ (vec 2 A) (vec 2 A)

private def truncKernel (A x y : ℝ) : ℂ :=
  feature 0 A x * conj (feature 0 A y) + feature 1 A x * conj (feature 1 A y) +
    feature 2 A x * conj (feature 2 A y)

private theorem feature_integrable_mul (n : ℕ) (A : ℝ) (f : WindowL2) :
    Integrable (fun y => conj (feature n A y) * f y) windowMeasure := by
  have h := L2.integrable_inner (𝕜 := ℂ) (vec n A) f
  apply h.congr
  filter_upwards [vec_ae n A] with x hx
  rw [hx]
  exact RCLike.inner_apply' _ _

private theorem rank_apply_integral (n : ℕ) (A : ℝ) (f : WindowL2) :
    rankOne ℂ (vec n A) (vec n A) f =ᵐ[windowMeasure]
      (fun x => ∫ y, feature n A x * conj (feature n A y) * f y ∂windowMeasure) := by
  rw [rankOne_apply]
  filter_upwards [Lp.coeFn_smul ⟪vec n A, f⟫_ℂ (vec n A), vec_ae n A] with x hs hx
  rw [hs]
  change ⟪vec n A, f⟫_ℂ * vec n A x = _
  rw [hx, mul_comm, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [vec_ae n A] with y hy
  rw [hy, RCLike.inner_apply', mul_assoc]

private theorem truncation_apply (A : ℝ) (f : WindowL2) :
    truncation A f =ᵐ[windowMeasure] (fun x => ∫ y, truncKernel A x y * f y ∂windowMeasure) := by
  let g (n : ℕ) := rankOne ℂ (vec n A) (vec n A) f
  change ⇑(g 0 + g 1 + g 2) =ᵐ[windowMeasure] _
  filter_upwards [Lp.coeFn_add (g 0 + g 1) (g 2), Lp.coeFn_add (g 0) (g 1),
    rank_apply_integral 0 A f, rank_apply_integral 1 A f, rank_apply_integral 2 A f] with
    x hxyz hxy hx hy hz
  simp only [Pi.add_apply] at hxyz hxy
  rw [hxyz, hxy, hx, hy, hz]
  have hi (n : ℕ) :
      Integrable (fun y => feature n A x * conj (feature n A y) * f y) windowMeasure := by
    simpa only [mul_assoc] using (feature_integrable_mul n A f).const_mul (feature n A x)
  simp_rw [truncKernel, add_mul]
  have h := integral_add ((hi 0).add (hi 1)) (hi 2)
  simp only [Pi.add_apply, integral_add (hi 0) (hi 1)] at h
  exact h.symm

private theorem truncation_error {A : ℝ} (hA : 0 ≤ A) :
    ‖windowOperator A - truncation A‖ ≤ A ^ 6 / 64 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  suffices h : ∀ᵐ x ∂windowMeasure,
      ‖((windowOperator A - truncation A) f) x‖ ≤ A ^ 6 / 64 * ‖f‖ by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by positivity) h
  simp only [sub_apply]
  filter_upwards [Lp.coeFn_sub (windowOperator A f) (truncation A f),
    windowOperator_apply A f, truncation_apply A f, ae_window] with x hsub hw ht hx
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hw, ht]
  have hint : Integrable (fun y => truncKernel A x y * f y) windowMeasure := by
    simp_rw [truncKernel, add_mul, mul_assoc]
    exact (((feature_integrable_mul 0 A f).const_mul _).add
      ((feature_integrable_mul 1 A f).const_mul _)).add
      ((feature_integrable_mul 2 A f).const_mul _)
  rw [← integral_sub (windowKernel_integrable A x f) hint]
  simp_rw [← sub_mul]
  refine (norm_integral_le_of_norm_le ((window_integrable f).norm.const_mul (A ^ 6 / 64))
    ?_).trans ?_
  · filter_upwards [ae_window] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (kernel_tail hA hx hy) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (window_l1_bound f) (by positivity)

private theorem young_sq (a b k : ℝ) (hk : 0 < k) :
    (a + b) ^ 2 ≤ (1 + k) * a ^ 2 + (1 + k⁻¹) * b ^ 2 := by
  apply (le_of_mul_le_mul_right ?_ hk)
  have he : k⁻¹ * k = 1 := inv_mul_cancel₀ hk.ne'
  linear_combination sq_nonneg (k * a - b) +
    -(b ^ 2) * he

private theorem rayleigh_rank_three (e u v f : WindowL2) (α : ℝ) :
    ((α : ℂ) • rankOne ℂ e e + rankOne ℂ u u + rankOne ℂ v v).reApplyInnerSelf f =
      α * ‖⟪e, f⟫_ℂ‖ ^ 2 + ‖⟪u, f⟫_ℂ‖ ^ 2 + ‖⟪v, f⟫_ℂ‖ ^ 2 := by
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, add_apply, smul_apply,
    rankOne_apply, inner_add_left, smul_smul, inner_smul_left, map_mul, Complex.conj_ofReal,
    RCLike.re_to_complex, mul_assoc]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re]

private theorem rank_three_norm (e u v : WindowL2) (he : ‖e‖ = 1)
    {α β : ℝ} (hβ : 0 < β) (hgap : β + 1 / 2 ≤ α)
    (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ β) :
    let T := (α : ℂ) • rankOne ℂ e e + rankOne ℂ u u + rankOne ℂ v v
    let s := ‖⟪u, e⟫_ℂ‖ ^ 2 + ‖⟪v, e⟫_ℂ‖ ^ 2
    α + s ≤ ‖T‖ ∧ ‖T‖ ≤ α + (1 + 2 * β) * s := by
  dsimp only
  let T := (α : ℂ) • rankOne ℂ e e + rankOne ℂ u u + rankOne ℂ v v
  let s := ‖⟪u, e⟫_ℂ‖ ^ 2 + ‖⟪v, e⟫_ℂ‖ ^ 2
  have ha : 0 ≤ α := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  change α + s ≤ ‖T‖ ∧ ‖T‖ ≤ α + (1 + 2 * β) * s
  have hRay (f : WindowL2) : T.reApplyInnerSelf f =
      α * ‖⟪e, f⟫_ℂ‖ ^ 2 + ‖⟪u, f⟫_ℂ‖ ^ 2 + ‖⟪v, f⟫_ℂ‖ ^ 2 :=
    rayleigh_rank_three e u v f α
  constructor
  · have h := T.rayleighQuotient_le_norm e
    rw [ContinuousLinearMap.rayleighQuotient, hRay,
      inner_self_eq_norm_sq_to_K, he] at h
    have hnonneg : 0 ≤ α + ‖⟪u, e⟫_ℂ‖ ^ 2 + ‖⟪v, e⟫_ℂ‖ ^ 2 := by positivity
    simpa [s, ← add_assoc, abs_of_nonneg hnonneg] using h
  · have hsym : (T : WindowL2 →ₗ[ℂ] WindowL2).IsSymmetric := by
      intro x y
      change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
      simp only [T, add_apply, smul_apply,
        rankOne_apply, inner_add_left, inner_add_right, smul_smul, inner_smul_left,
        inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
      ring
    rw [T.norm_eq_iSup_rayleighQuotient hsym]
    apply ciSup_le
    intro f
    by_cases hf : f = 0
    · simpa [hf] using (show 0 ≤ α + (1 + 2 * β) * s by positivity)
    let c := ⟪e, f⟫_ℂ
    let w := f - c • e
    have hf' : f = c • e + w := by simp [w]
    have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
    have hw : ⟪e, w⟫_ℂ = 0 := by simp only [w, inner_sub_right, inner_smul_right, hee, mul_one, c, sub_self]
    have hnorm : ‖f‖ ^ 2 = ‖c‖ ^ 2 + ‖w‖ ^ 2 := by
      calc
        _ = ‖c • e + w‖ ^ 2 := congrArg (fun z : WindowL2 => ‖z‖ ^ 2) hf'
        _ = _ := by
          rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
            (c • e) w (by simp [inner_smul_left, hw]), norm_smul, he, mul_one]
          ring
    have hk : 0 < 2 * β := by positivity
    have hterm (z : WindowL2) :
        ‖⟪z, f⟫_ℂ‖ ^ 2 ≤ (1 + 2 * β) * (‖c‖ ^ 2 * ‖⟪z, e⟫_ℂ‖ ^ 2) +
          (1 + (2 * β)⁻¹) * (‖z‖ ^ 2 * ‖w‖ ^ 2) := by
      rw [hf', inner_add_right, inner_smul_right]
      have hle : ‖c * ⟪z, e⟫_ℂ + ⟪z, w⟫_ℂ‖ ≤
          ‖c‖ * ‖⟪z, e⟫_ℂ‖ + ‖z‖ * ‖w‖ := by
        exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exact norm_inner_le_norm _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
        (by simpa only [mul_pow] using young_sq (‖c‖ * ‖⟪z, e⟫_ℂ‖) (‖z‖ * ‖w‖) (2 * β) hk)
    have htail : (1 + (2 * β)⁻¹) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ α := by
      calc
        _ ≤ (1 + (2 * β)⁻¹) * β := mul_le_mul_of_nonneg_left huv (by positivity)
        _ = β + 1 / 2 := by field_simp
        _ ≤ α := hgap
    rw [ContinuousLinearMap.rayleighQuotient, hRay, abs_of_nonneg (div_nonneg
      (by positivity) (sq_nonneg _)), div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf)), hnorm]
    have htail' := mul_le_mul_of_nonneg_right htail (sq_nonneg ‖w‖)
    have hs' : 0 ≤ (1 + 2 * β) * s * ‖w‖ ^ 2 := by positivity
    dsimp [s] at hs' ⊢
    dsimp [c] at hterm hnorm htail' hs' ⊢
    linarith [hterm u, hterm v]

private theorem scalar_estimates {A : ℝ} (hA : 0 ≤ A) (hsmall : A ≤ 1 / 2) :
    let α := ‖vec 0 A‖ ^ 2
    let c := ‖⟪vec 0 A, vec 1 A⟫_ℂ‖
    let d := ‖⟪vec 0 A, vec 2 A⟫_ℂ‖
    1 - A ^ 2 / 12 ≤ α ∧
    1 - A ^ 2 / 12 + A ^ 4 / 80 - A ^ 6 / 448 ≤ α ∧
    α ≤ 1 - A ^ 2 / 12 + A ^ 4 / 80 ∧ α ≤ 1 ∧
    A ^ 2 / 12 - 2 * (A ^ 4 / 80) ≤ c ∧ c ≤ A ^ 2 / 12 ∧
    A ^ 2 / 12 - 4 * (A ^ 4 / 80) ≤ d ∧ d ≤ A ^ 2 / 12 ∧
    ‖vec 1 A‖ ^ 2 + ‖vec 2 A‖ ^ 2 ≤ A ^ 2 / 12 + A ^ 4 / 80 := by
  let t := coord A
  have hp (n : ℕ) : Integrable (fun x => t x ^ n) windowMeasure :=
    window_contIntegrable (by unfold t coord; fun_prop)
  have h2 : (∫ x, t x ^ 2 ∂windowMeasure) = A ^ 2 / 12 := by
    rw [moment]
    ring
  have h4 : (∫ x, t x ^ 4 ∂windowMeasure) = A ^ 4 / 80 := by
    rw [moment]
    ring
  have h6 : (∫ x, t x ^ 6 ∂windowMeasure) = A ^ 6 / 448 := by
    rw [moment]
    ring
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) windowMeasure := integrable_const _
  have hcont : Continuous t := by unfold t coord; fun_prop
  have hden (n : ℕ) : Continuous (fun x => (1 + t x ^ 2) ^ n) :=
    (continuous_const.add (hcont.pow 2)).pow n
  have hf {f : ℝ → ℝ} (hc : Continuous f) (n : ℕ) :
      Integrable (fun x => f x / (1 + t x ^ 2) ^ n) windowMeasure :=
    window_contIntegrable (hc.div (hden n) (fun _ => by positivity))
  have hs : ∀ᵐ x ∂windowMeasure, t x ^ 2 ≤ 1 := by
    filter_upwards [ae_window] with x hx
    have h := (coord_bound hA hx).trans (show A / 2 ≤ 1 by linarith)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsingle (x : ℝ) :
      1 - t x ^ 2 ≤ 1 / (1 + t x ^ 2) ∧
      1 - t x ^ 2 + t x ^ 4 - t x ^ 6 ≤ 1 / (1 + t x ^ 2) ∧
      1 / (1 + t x ^ 2) ≤ 1 - t x ^ 2 + t x ^ 4 := by
    have hpos : 0 < 1 + t x ^ 2 := by positivity
    refine ⟨(le_div_iff₀ hpos).2 ?_, (le_div_iff₀ hpos).2 ?_,
      (div_le_iff₀ hpos).2 ?_⟩
    · nlinarith [pow_nonneg (sq_nonneg (t x)) 2]
    · nlinarith [pow_nonneg (sq_nonneg (t x)) 4]
    · nlinarith [pow_nonneg (sq_nonneg (t x)) 3]
  have hα : ‖vec 0 A‖ ^ 2 = ∫ x, 1 / (1 + t x ^ 2) ∂windowMeasure := by
    simpa [t] using norm_vec_sq 0 A
  have haI : Integrable (fun x => 1 / (1 + t x ^ 2)) windowMeasure := by
    simpa using hf (continuous_const (y := (1 : ℝ))) 1
  have ha₁ := integral_mono (hconst.sub (hp 2)) haI (fun x => (hsingle x).1)
  have ha₂ := integral_mono (((hconst.sub (hp 2)).add (hp 4)).sub (hp 6)) haI
    (fun x => (hsingle x).2.1)
  have ha₃ := integral_mono haI ((hconst.sub (hp 2)).add (hp 4)) (fun x => (hsingle x).2.2)
  have ha₄ := integral_mono haI hconst
    (fun x => (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (t x)]))
  have haInt : (∫ _ : ℝ, (1 : ℝ) ∂windowMeasure) = 1 := by simp
  have hsub := integral_sub hconst (hp 2)
  have hadd := integral_add (hconst.sub (hp 2)) (hp 4)
  have hsub' := integral_sub ((hconst.sub (hp 2)).add (hp 4)) (hp 6)
  simp only [Pi.add_apply, Pi.sub_apply] at hsub hadd hsub'
  simp only [Pi.add_apply, Pi.sub_apply] at ha₁ ha₂ ha₃
  rw [hsub, haInt, h2, ← hα] at ha₁
  rw [hsub', hadd, hsub, haInt, h2, h4, h6, ← hα] at ha₂
  rw [hadd, hsub, haInt, h2, h4, ← hα] at ha₃
  rw [haInt, ← hα] at ha₄
  have hcI : Integrable (overlapOne A) windowMeasure := hf (hcont.pow 2) 2
  have hdI : Integrable (overlapTwo A) windowMeasure := hf ((hcont.pow 2).sub (hcont.pow 4)) 3
  have hc0 : ∀ x, 0 ≤ overlapOne A x := fun x => by unfold overlapOne; positivity
  have hd0 : ∀ᵐ x ∂windowMeasure, 0 ≤ overlapTwo A x := by
    filter_upwards [hs] with x hx
    change 0 ≤ (t x ^ 2 - t x ^ 4) / (1 + t x ^ 2) ^ 3
    exact div_nonneg (by nlinarith [mul_nonneg (sq_nonneg (t x)) (sub_nonneg.mpr hx)])
      (by positivity)
  have hc : ‖⟪vec 0 A, vec 1 A⟫_ℂ‖ = ∫ x, overlapOne A x ∂windowMeasure := by
    rw [overlapOne_inner, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hc0)]
  have hd : ‖⟪vec 0 A, vec 2 A⟫_ℂ‖ = ∫ x, overlapTwo A x ∂windowMeasure := by
    rw [overlapTwo_inner, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg_of_ae hd0)]
  have hc₁ : ∀ x, t x ^ 2 - 2 * t x ^ 4 ≤ overlapOne A x := by
    intro x
    change t x ^ 2 - 2 * t x ^ 4 ≤ t x ^ 2 / (1 + t x ^ 2) ^ 2
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [pow_nonneg (sq_nonneg (t x)) 3, pow_nonneg (sq_nonneg (t x)) 4]
  have hd₁ : ∀ x, t x ^ 2 - 4 * t x ^ 4 ≤ overlapTwo A x := by
    intro x
    change t x ^ 2 - 4 * t x ^ 4 ≤ (t x ^ 2 - t x ^ 4) / (1 + t x ^ 2) ^ 3
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [pow_nonneg (sq_nonneg (t x)) 3, pow_nonneg (sq_nonneg (t x)) 4,
      pow_nonneg (sq_nonneg (t x)) 5]
  have hden' (x : ℝ) (n : ℕ) : 1 ≤ (1 + t x ^ 2) ^ n :=
    one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  have hc₂ : ∀ x, overlapOne A x ≤ t x ^ 2 := fun x =>
    div_le_self (sq_nonneg _) (hden' x 2)
  have hd₂ : ∀ x, overlapTwo A x ≤ t x ^ 2 := by
    intro x
    change (t x ^ 2 - t x ^ 4) / (1 + t x ^ 2) ^ 3 ≤ t x ^ 2
    exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans
      (div_le_self (sq_nonneg _) (hden' x 3))
  have hc₁' := integral_mono ((hp 2).sub ((hp 4).const_mul 2)) hcI hc₁
  have hd₁' := integral_mono ((hp 2).sub ((hp 4).const_mul 4)) hdI hd₁
  have hc₂' := integral_mono hcI (hp 2) hc₂
  have hd₂' := integral_mono hdI (hp 2) hd₂
  have hsubOverlap (k : ℝ) :
      (∫ x, t x ^ 2 - k * t x ^ 4 ∂windowMeasure) = A ^ 2 / 12 - k * (A ^ 4 / 80) := by
    rw [integral_sub (hp 2) ((hp 4).const_mul k), integral_const_mul, h2, h4]
  simp only [Pi.sub_apply] at hc₁' hd₁'
  rw [hsubOverlap, ← hc] at hc₁'
  rw [hsubOverlap, ← hd] at hd₁'
  rw [h2, ← hc] at hc₂'
  rw [h2, ← hd] at hd₂'
  have hvec (n : ℕ) : ‖vec n A‖ ^ 2 ≤ ∫ x, t x ^ (2 * n) ∂windowMeasure := by
    rw [norm_vec_sq]
    exact integral_mono (hf (hcont.pow (2 * n)) (n + 1)) (hp _) fun x =>
      div_le_self (by rw [pow_mul]; positivity) (hden' x (n + 1))
  have hvec₁ := hvec 1
  have hvec₂ := hvec 2
  norm_num only [Nat.reduceMul, h2, h4] at hvec₁ hvec₂
  exact ⟨ha₁, ha₂, ha₃, ha₄, hc₁', hc₂', hd₁', hd₂', add_le_add hvec₁ hvec₂⟩

private theorem truncation_bounds {A : ℝ} (hA : 0 < A) (hsmall : A ≤ 1 / 2) :
    let α := ‖vec 0 A‖ ^ 2
    let d := ‖⟪vec 0 A, vec 1 A⟫_ℂ‖ ^ 2 + ‖⟪vec 0 A, vec 2 A⟫_ℂ‖ ^ 2
    α + d / α ≤ ‖truncation A‖ ∧
    ‖truncation A‖ ≤ α + (1 + A ^ 2 / 5) * (d / α) := by
  dsimp only
  let g := vec 0 A
  let r := ‖g‖
  let α := r ^ 2
  let e : WindowL2 := (↑r⁻¹ : ℂ) • g
  let β := A ^ 2 / 10
  have hA2 : A ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hsmall)]
  have hA4 : A ^ 4 ≤ A ^ 2 / 4 := by nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hA2)]
  obtain ⟨ha, _, _, _, _, _, _, _, huv⟩ := scalar_estimates hA.le hsmall
  have ha' : 1 - A ^ 2 / 12 ≤ α := ha
  have hα : 0 < α := by linarith
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := le_antisymm h (norm_nonneg g)
    simp [α, this] at hα
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hg : g = (r : ℂ) • e := by
    unfold e
    rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hrC, one_smul]
  have hT : truncation A = (α : ℂ) • rankOne ℂ e e +
      rankOne ℂ (vec 1 A) (vec 1 A) + rankOne ℂ (vec 2 A) (vec 2 A) := by
    have h : rankOne ℂ g g = (α : ℂ) • rankOne ℂ e e := by
      apply ContinuousLinearMap.ext
      intro f
      rw [hg]
      simp only [rankOne_apply, inner_smul_left, Complex.conj_ofReal, smul_smul,
        smul_apply, α, Complex.ofReal_pow]
      congr 1
      ring
    exact congrArg (fun R : WindowL2 →L[ℂ] WindowL2 =>
      R + rankOne ℂ (vec 1 A) (vec 1 A) + rankOne ℂ (vec 2 A) (vec 2 A)) h
  have heq (z : WindowL2) : ‖⟪z, e⟫_ℂ‖ ^ 2 = ‖⟪g, z⟫_ℂ‖ ^ 2 / α := by
    rw [norm_inner_symm z e]
    simp only [e, inner_smul_left, Complex.conj_ofReal, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow, α]
    ring
  have hgap : β + 1 / 2 ≤ α := by dsimp [β]; linarith
  have hsum : ‖vec 1 A‖ ^ 2 + ‖vec 2 A‖ ^ 2 ≤ β := by dsimp [β]; linarith
  have h := rank_three_norm e (vec 1 A) (vec 2 A) he (show 0 < β by dsimp [β]; positivity) hgap hsum
  dsimp only at h
  rw [← hT, heq, heq, ← add_div] at h
  simpa [β, g, α, r, show 2 * (A ^ 2 / 10) = A ^ 2 / 5 by ring] using h

/-- The physical probability-window norm has a quartic expansion with a uniform sixth-order
error through half-width one half. -/
theorem physical_window_operator_short_expansion {A : ℝ} (hA : 0 < A) (hsmall : A ≤ 1 / 2) :
    1 - A ^ 2 / 12 + 19 * A ^ 4 / 720 - (17 / 560) * A ^ 6 ≤ ‖physicalOperator hA‖ ∧
      ‖physicalOperator hA‖ ≤ 1 - A ^ 2 / 12 + 19 * A ^ 4 / 720 + (35 / 1728) * A ^ 6 := by
  let α := ‖vec 0 A‖ ^ 2
  let c := ‖⟪vec 0 A, vec 1 A⟫_ℂ‖
  let d := ‖⟪vec 0 A, vec 2 A⟫_ℂ‖
  let m := A ^ 2 / 12
  let p := A ^ 4 / 80
  have hm : 0 ≤ m := by unfold m; positivity
  have hA2 : A ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hsmall)]
  have hA4 : A ^ 4 ≤ A ^ 2 / 4 := by nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hA2)]
  have ha : 1 - m ≤ α := (scalar_estimates hA.le hsmall).1
  have hα : 0 < α := by dsimp [m] at ha; linarith
  obtain ⟨_, haL, haU, ha₁, hcL, hcU, hdL, hdU, _⟩ := scalar_estimates hA.le hsmall
  have hnonneg : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hLow : 2 * m ^ 2 - 12 * m * p ≤ (c ^ 2 + d ^ 2) / α := by
    have hc' : m - 2 * p ≤ c := hcL
    have hd' : m - 4 * p ≤ d := hdL
    have hbase : 2 * m ^ 2 - 12 * m * p ≤ c ^ 2 + d ^ 2 := by
      nlinarith [sq_nonneg (c - m), sq_nonneg (d - m),
        mul_nonneg hm (sub_nonneg.mpr hc'), mul_nonneg hm (sub_nonneg.mpr hd')]
    exact hbase.trans ((le_div_iff₀ hα).2 (mul_le_of_le_one_right hnonneg ha₁))
  have hHigh : (1 + A ^ 2 / 5) * ((c ^ 2 + d ^ 2) / α) ≤
      (1 + A ^ 2 / 3) * (2 * m ^ 2) := by
    have hcoeff : (1 + A ^ 2 / 5) / α ≤ 1 + A ^ 2 / 3 := by
      apply (div_le_iff₀ hα).2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
      dsimp [m]
      nlinarith
    have hbound : c ^ 2 + d ^ 2 ≤ 2 * m ^ 2 := by
      have hc' : c ≤ m := hcU
      have hd' : d ≤ m := hdU
      have hc0 : 0 ≤ c := norm_nonneg _
      have hd0 : 0 ≤ d := norm_nonneg _
      linarith [pow_le_pow_left₀ hc0 hc' 2, pow_le_pow_left₀ hd0 hd' 2]
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right hcoeff hnonneg).trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))
  obtain ⟨hTL, hTU⟩ := truncation_bounds hA hsmall
  change α + (c ^ 2 + d ^ 2) / α ≤ ‖truncation A‖ at hTL
  change ‖truncation A‖ ≤ α + (1 + A ^ 2 / 5) * ((c ^ 2 + d ^ 2) / α) at hTU
  have htail := (abs_norm_sub_norm_le (windowOperator A) (truncation A)).trans
    (truncation_error hA.le)
  rw [physicalOperator_norm hA]
  obtain ⟨htL, htU⟩ := abs_le.mp htail
  dsimp [m, p] at hLow hHigh
  constructor <;> nlinarith [pow_nonneg hA.le 6]

end D5.S3.Analytic.Fourier.CauchyWindowShort
