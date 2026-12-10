/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: The attained share curvature has an exact joint limit at the small-scale saturation tie. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate

/-! The normalized ratio Hessians control the squared-defect rate on the moving segment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature

open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedTransition (physicalDepth)
open WeightedToleranceCrossover
  (allocationCost anchor bracket critical criticalParameter critical_parameter discount
    discountDeriv
    endpointDeriv endpoint_deriv_sub outer profile profileDeriv profile_deriv profile_deriv_deriv
    reciprocal reciprocalDeriv reciprocal_deriv reciprocal_deriv_deriv s scaleFromCritical
    scaledThreshold scaledThreshold_continuousAt sign_discount threshold)
open WeightedToleranceExpansion (weighted_tolerance_expansion)
open WeightedToleranceNearSharp (optimizer_depth_limit)
open WeightedToleranceSaturation
  (critical_derivative_formula critical_mem depth depth_le_one depth_mem physical_depth
    ratio_from_depth_legal transformed_slice_deriv transformedSlice)
open WeightedToleranceSaturationCurvatureRate (discount_derivative ratio_derivative)
open WeightedToleranceShareCurvature
  (attained_stationary depthDiscount weighted_anchor_share_curvature)

noncomputable section

private noncomputable def profileSecond (t x : ℝ) : ℝ :=
  -(t ^ 2) / (8 * Real.sqrt (1 - t * x) ^ 3)

private noncomputable def reciprocalSecond (x : ℝ) : ℝ :=
  6 / x ^ 4 + 2 / x ^ 3 + 2 / (1 - x) ^ 3

private noncomputable def endpointSecond (γ q t p x : ℝ) : ℝ :=
  2 * (8 - 2 * t) * (γ * outer t - q * p * anchor t) / (1 - x) ^ 3 +
    q * (8 - 2 * t) * (profileSecond t x * reciprocal x +
      2 * profileDeriv t p x * reciprocalDeriv x + profile t p x * reciprocalSecond x)

private noncomputable def discountSecond (t x : ℝ) : ℝ :=
  (8 - 2 * t) * (2 * outer t / (1 - x) ^ 3 + t / (2 * x ^ 3))

private theorem endpoint_second {γ q t p x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (endpointDeriv γ q t p) (endpointSecond γ q t p x) x := by
  have hg := sub_pos.mpr hx.2
  have hs : 0 < 1 - t * x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht.2).trans_lt hx.2)
  let k := (8 - 2 * t) * (γ * outer t - q * p * anchor t)
  have hz := hasDerivAt_id x
  have hR := (hasDerivAt_const x k).div ((hz.const_sub 1).pow 2) (pow_ne_zero _ hg.ne')
  have hreg : HasDerivAt (fun u => k / (1 - u) ^ 2) (2 * k / (1 - x) ^ 3) x := by
    convert hR using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [hg.ne']
      ring
  have h₁ := (profile_deriv_deriv (t := t) (p := p) hs).mul (reciprocal_deriv hx.1 hg)
  have h₂ := (profile_deriv (t := t) (p := p) hs).mul (reciprocal_deriv_deriv hx.1 hg)
  convert hreg.fun_add ((h₁.fun_add h₂).const_mul (q * (8 - 2 * t))) using 1
  · rfl
  · dsimp [endpointSecond, profileSecond, reciprocalSecond, k]
    ring

private theorem discount_second {t x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (discountDeriv t) (discountSecond t x) x := by
  have h := hasDerivAt_id x
  have hx0 := mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hx.1.ne')
  have hx1 := pow_ne_zero 2 (sub_pos.mpr hx.2).ne'
  have hcalc := (((hasDerivAt_const x (outer t)).div ((h.const_sub 1).pow 2) hx1).fun_sub
    ((hasDerivAt_const x t).div ((h.pow 2).const_mul 4) hx0)).const_mul (8 - 2 * t)
  convert hcalc using 1
  · rfl
  · simp only [discountSecond, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring

private theorem stationary_ratio_derivatives {γ q t p x : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hx : x ∈ Ioo 0 1)
    (hstationary : endpointDeriv γ q t p x = 0) :
    let a := depth t x
    let J := 2 * (1 - a) / t
    deriv (deriv (transformedSlice γ q t p)) a = endpointSecond γ q t p x * J ^ 2 ∧
      deriv (depthDiscount t) a = discountDeriv t x * J := by
  dsimp only
  let a := depth t x
  let X := fun u => physicalDepth u / t
  let J := fun u => 2 * (1 - u) / t
  have ha := depth_mem ht hx
  have hXa : X a = x := by
    dsimp [X, a]
    rw [physical_depth ((mul_le_of_le_one_left hx.1.le ht.2).trans hx.2.le),
      mul_div_cancel_left₀ _ ht.1.ne']
  have hX (u : ℝ) : HasDerivAt X (J u) u := ratio_derivative t u
  have hF (u : ℝ) (hu : u ∈ Ioo 0 (depth t 1)) :
      deriv (transformedSlice γ q t p) u = endpointDeriv γ q t p (X u) * J u := by
    exact (transformed_slice_deriv ht hp hq hγ hu).deriv
  have he : deriv (transformedSlice γ q t p) =ᶠ[𝓝 a]
      fun u => endpointDeriv γ q t p (X u) * J u := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu using hF u hu
  have hJ : DifferentiableAt ℝ J a := by dsimp [J]; fun_prop
  have hE := ((endpoint_second (γ := γ) (q := q) (p := p) ht
    (ratio_from_depth_legal ht ha)).comp a (hX a)).fun_mul hJ.hasDerivAt
  change HasDerivAt (fun u => endpointDeriv γ q t p (X u) * J u)
    (endpointSecond γ q t p (X a) * J a * J a + endpointDeriv γ q t p (X a) * deriv J a) a at hE
  refine ⟨?_, ?_⟩
  · change deriv (deriv (transformedSlice γ q t p)) a = endpointSecond γ q t p x * J a ^ 2
    rw [he.deriv_eq, hE.deriv, hXa, hstationary, zero_mul, add_zero]
    ring
  · have h := (discount_derivative (t := t) (ratio_from_depth_legal ht ha)).comp a (hX a)
    change HasDerivAt (depthDiscount t) (discountDeriv t (X a) * J a) a at h
    rw [hXa] at h
    exact h.deriv

private theorem normalized_hessians {γ : ℝ} {q t p v x : ℕ → ℝ}
    (hγ : 0 < γ) (hvpos : ∀ n, 0 < v n) (hxlegal : ∀ n, x n ∈ Ioo 0 1)
    (htlegal : ∀ n, t n ∈ Ioc 0 1) (hplegal : ∀ n, p n ∈ Icc 0 1)
    (hv : Tendsto v atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0))
    (hxv : Tendsto (fun n => x n / v n) atTop (𝓝 1))
    (htv : Tendsto (fun n => t n / v n ^ 2) atTop (𝓝 4))
    (hqv : Tendsto (fun n => q n / (γ * v n ^ 3)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => v n * endpointSecond γ (q n) (t n) (p n) (x n) / γ) atTop (𝓝 24) ∧
      Tendsto (fun n => v n * discountSecond (t n) (x n)) atTop (𝓝 16) := by
  let z := fun n => x n / v n
  have hx : Tendsto x atTop (𝓝 0) := by
    have h : Tendsto (fun n => z n * v n) atTop (𝓝 0) := by simpa using hxv.mul hv
    exact h.congr fun n => div_mul_cancel₀ (x n) (hvpos n).ne'
  have hq : Tendsto q atTop (𝓝 0) := by
    have h : Tendsto (fun n => q n / (γ * v n ^ 3) * (γ * v n ^ 3)) atTop (𝓝 0) := by
      simpa using hqv.mul ((hv.pow 3).const_mul γ)
    exact h.congr fun n => div_mul_cancel₀ (q n) (mul_pos hγ (pow_pos (hvpos n) 3)).ne'
  have hpt : Tendsto (fun n => p n * t n) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₀ ht ?_ ?_
    · intro n
      exact mul_nonneg (hplegal n).1 (htlegal n).1.le
    · intro n
      exact mul_le_of_le_one_left (htlegal n).1.le (hplegal n).2
  have htgap : Tendsto (fun n => 1 - t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hgap : Tendsto (fun n => 1 - x n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  have hroot : Tendsto (fun n => Real.sqrt (1 - t n * x n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.mul hx)).sqrt
  have hO : Tendsto (fun n => outer (t n)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add htgap.sqrt).div_const 2
    convert h using 1 <;> norm_num [outer]
  have hB : Tendsto (fun n => anchor (t n)) atTop (𝓝 1) := by
    simpa [anchor] using hO.sub (ht.div_const 4)
  have hA : Tendsto (fun n => 8 - 2 * t n) atTop (𝓝 8) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).sub (ht.const_mul 2)
  have hP : Tendsto (fun n => profile (t n) (p n) (x n)) atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hroot).div_const 2).sub
      ((hpt.mul hx).div_const 4)
    convert h using 1 <;> norm_num [profile]
  have hP₁ : Tendsto (fun n => profileDeriv (t n) (p n) (x n)) atTop (𝓝 0) := by
    have h := (ht.neg.div (hroot.const_mul 4) (by norm_num)).sub (hpt.div_const 4)
    convert h using 1 <;> norm_num [profileDeriv]
  have hP₂ : Tendsto (fun n => profileSecond (t n) (x n)) atTop (𝓝 0) := by
    have h := (ht.pow 2).neg.div ((hroot.pow 3).const_mul 8) (by norm_num)
    rw [show (-(0 ^ 2) / (8 * 1 ^ 3) : ℝ) = 0 by norm_num] at h
    exact h.congr fun _ => rfl
  have hR₂ : Tendsto (fun n => v n ^ 2 * reciprocal (x n)) atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).div (hxv.pow 2) (by norm_num)).add
        (hv.div hxv one_ne_zero)).add ((hv.pow 2).div hgap one_ne_zero)
    rw [show (1 / 1 ^ 2 + 0 / 1 + 0 ^ 2 / 1 : ℝ) = 1 by norm_num] at h
    apply h.congr
    intro n
    change 1 / z n ^ 2 + v n / z n + v n ^ 2 / (1 - x n) = _
    dsimp [z, reciprocal]
    field_simp [(hvpos n).ne', (hxlegal n).1.ne', (sub_pos.mpr (hxlegal n).2).ne']
  have hR₃ : Tendsto (fun n => v n ^ 3 * reciprocalDeriv (x n)) atTop (𝓝 (-2)) := by
    have h := (((tendsto_const_nhds (x := (-2 : ℝ))).div (hxv.pow 3) (by norm_num)).sub
        (hv.div (hxv.pow 2) (by norm_num))).add ((hv.pow 3).div (hgap.pow 2) (by norm_num))
    rw [show (-2 / 1 ^ 3 - 0 / 1 ^ 2 + 0 ^ 3 / 1 ^ 2 : ℝ) = -2 by norm_num] at h
    apply h.congr
    intro n
    change -2 / z n ^ 3 - v n / z n ^ 2 + v n ^ 3 / (1 - x n) ^ 2 = _
    dsimp [z, reciprocalDeriv]
    field_simp [(hvpos n).ne', (hxlegal n).1.ne', (sub_pos.mpr (hxlegal n).2).ne']
  have hR₄ : Tendsto (fun n => v n ^ 4 * reciprocalSecond (x n)) atTop (𝓝 6) := by
    have h := (((tendsto_const_nhds (x := (6 : ℝ))).div (hxv.pow 4) (by norm_num)).add
        ((hv.const_mul 2).div (hxv.pow 3) (by norm_num))).add
      (((hv.pow 4).const_mul 2).div (hgap.pow 3) (by norm_num))
    rw [show (6 / 1 ^ 4 + 2 * 0 / 1 ^ 3 + 2 * 0 ^ 4 / 1 ^ 3 : ℝ) = 6 by norm_num] at h
    apply h.congr
    intro n
    change 6 / z n ^ 4 + 2 * v n / z n ^ 3 + 2 * v n ^ 4 / (1 - x n) ^ 3 = _
    dsimp [z, reciprocalSecond]
    field_simp [(hvpos n).ne', (hxlegal n).1.ne', (sub_pos.mpr (hxlegal n).2).ne']
  have hReg : Tendsto (fun n => v n *
        (2 * (8 - 2 * t n) * (γ * outer (t n) - (q n * p n) * anchor (t n)) /
          (1 - x n) ^ 3) / γ) atTop (𝓝 0) := by
    have hqp : Tendsto (fun n => q n * p n) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun n => |q n|) ?_ (by simpa using hq.abs)
      filter_upwards with n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hplegal n).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hplegal n).2
    have hprod := (hA.const_mul 2).mul ((hO.const_mul γ).sub (hqp.mul hB))
    have h := (hv.mul (hprod.div (hgap.pow 3) (by norm_num))).div_const γ
    simpa [Pi.div_apply] using h
  constructor
  · have hsing := (((hv.pow 2).mul hP₂).mul hR₂).add
        (((hv.mul hP₁).const_mul 2).mul hR₃) |>.add (hP.mul hR₄)
    have h := hReg.add ((hqv.mul hA).mul hsing)
    rw [show (0 + 1 / 2 * 8 * (0 ^ 2 * 0 * 1 + 2 * (0 * 0) * (-2) + 1 * 6) : ℝ) = 24
      by norm_num] at h
    apply h.congr
    intro n
    dsimp [endpointSecond]
    field_simp [hγ.ne', (hvpos n).ne']
  · have h := hA.mul ((((hv.mul hO).const_mul 2).div (hgap.pow 3) (by norm_num)).add
        (htv.div ((hxv.pow 3).const_mul 2) (by norm_num)))
    rw [show (8 * (2 * (0 * 1) / 1 ^ 3 + 4 / (2 * 1 ^ 3)) : ℝ) = 16 by norm_num] at h
    apply h.congr
    intro n
    change (8 - 2 * t n) *
      (2 * (v n * outer (t n)) / (1 - x n) ^ 3 + t n / v n ^ 2 / (2 * z n ^ 3)) = _
    dsimp [discountSecond, z]
    field_simp [(hvpos n).ne', (hxlegal n).1.ne', (sub_pos.mpr (hxlegal n).2).ne']

private theorem critical_parameter_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => criticalParameter (t n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (1 - t n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht |>.sqrt
  simpa [criticalParameter] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).div_const 2).sqrt

private theorem scaled_threshold_identity {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    v ^ 3 * threshold v = scaledThreshold v := by
  unfold threshold scaledThreshold bracket
  rw [mul_add]
  congr 1
  field_simp [hv.ne', (sub_pos.mpr hv1).ne']

private theorem normalized_tolerance_cube {t η : ℕ → ℝ}
    (htlegal : ∀ n, t n ∈ Ioc 0 1) (ht : Tendsto t atTop (𝓝 0))
    (hδ : Tendsto (fun n => 1 - η n ^ 3 * threshold (criticalParameter (t n))) atTop (𝓝 0)) :
    Tendsto (fun n => (η n / criticalParameter (t n)) ^ 3) atTop (𝓝 (1 / 2)) := by
  let v := fun n => criticalParameter (t n)
  have hv : Tendsto v atTop (𝓝 0) := critical_parameter_tendsto ht
  have hcont : ContinuousAt scaledThreshold 0 :=
    scaledThreshold_continuousAt (by norm_num [s]) (by norm_num)
  have hs : Tendsto (fun n => scaledThreshold (v n)) atTop (𝓝 2) := by
    have hzero : scaledThreshold 0 = 2 := by norm_num [scaledThreshold, s]
    simpa only [Function.comp_def, hzero] using hcont.tendsto.comp hv
  have hf := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).div hs (by norm_num)
  rw [sub_zero] at hf
  apply hf.congr'
  filter_upwards [hv.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hs.eventually_ne (by norm_num : (2 : ℝ) ≠ 0)] with n hv1 hs0
  have hv0 : 0 < v n := (critical_parameter (htlegal n)).1
  have hscale := scaled_threshold_identity hv0 hv1
  have hK : threshold (v n) ≠ 0 := by
    intro he
    apply hs0
    rw [← hscale, he, mul_zero]
  change (1 - (1 - η n ^ 3 * threshold (v n))) / scaledThreshold (v n) = (η n / v n) ^ 3
  rw [div_pow, ← hscale]
  field_simp [hv0.ne', hK]
  ring

private theorem normalized_tolerance {η v : ℕ → ℝ} (hη : ∀ n, 0 < η n)
    (hv : ∀ n, 0 < v n)
    (hlim : Tendsto (fun n => (η n / v n) ^ 3) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => η n / v n) atTop (𝓝 ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply (hlim.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num))).congr
  intro n
  rw [← Real.rpow_natCast_mul (div_pos (hη n) (hv n)).le (n := 3)]
  norm_num

private theorem on_ordered_secant {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ u ∈ Icc a b, HasDerivAt f (f' u) u) :
    ∃ u ∈ Icc a b, f b - f a = f' u * (b - a) := by
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => hf u (Ioo_subset_Icc_self hu))
  exact ⟨u, Ioo_subset_Icc_self hu, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

private theorem on_secant {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ∀ u ∈ Icc (min a b) (max a b), HasDerivAt f (f' u) u) :
    ∃ u ∈ Icc (min a b) (max a b), f b - f a = f' u * (b - a) := by
  rcases lt_or_gt_of_ne hab with h | h
  · simpa only [min_eq_left h.le, max_eq_right h.le] using
      on_ordered_secant h (by simpa only [min_eq_left h.le, max_eq_right h.le] using hf)
  · rw [min_eq_right h.le, max_eq_left h.le] at hf ⊢
    obtain ⟨u, hu, he⟩ := on_ordered_secant h hf
    exact ⟨u, hu, by linarith only [he]⟩

private theorem tendsto_segment_ratio {v a b u : ℕ → ℝ}
    (hv : ∀ n, 0 < v n)
    (ha : Tendsto (fun n => a n / v n) atTop (𝓝 1))
    (hb : Tendsto (fun n => b n / v n) atTop (𝓝 1))
    (hu : ∀ n, u n ∈ Icc (min (a n) (b n)) (max (a n) (b n))) :
    Tendsto (fun n => u n / v n) atTop (𝓝 1) := by
  have hmin : Tendsto (fun n => min (a n / v n) (b n / v n)) atTop (𝓝 1) := by
    simpa only [min_self] using ha.min hb
  have hmax : Tendsto (fun n => max (a n / v n) (b n / v n)) atTop (𝓝 1) := by
    simpa only [max_self] using ha.max hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
  · intro n
    rcases le_total (a n) (b n) with h | h
    · exact (min_le_left _ _).trans (div_le_div_of_nonneg_right
        (by simpa only [min_eq_left h] using (hu n).1) (hv n).le)
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (by simpa only [min_eq_right h] using (hu n).1) (hv n).le)
  · intro n
    rcases le_total (a n) (b n) with h | h
    · exact (div_le_div_of_nonneg_right
        (by simpa only [max_eq_right h] using (hu n).2) (hv n).le).trans (le_max_right _ _)
    · exact (div_le_div_of_nonneg_right
        (by simpa only [max_eq_left h] using (hu n).2) (hv n).le).trans (le_max_left _ _)

private theorem normalized_curvature_arithmetic {m q v d slope h : ℝ} {γ : ℝ}
    (hγ : γ ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0)
    (hm : -m = q ^ 2 * slope ^ 2 / h) :
    -m / (γ * v ^ 7 * d ^ 2) = (q / (γ * v ^ 3)) ^ 2 * (slope / d) ^ 2 / (v * h / γ) := by
  rw [hm]
  field_simp

private theorem depth_ratio {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
    physicalDepth (depth t x) / t = x := by
  rw [physical_depth ((mul_le_of_le_one_left hx.1.le ht.2).trans hx.2.le),
    mul_div_cancel_left₀ _ ht.1.ne']

private theorem endpoint_stationary {γ η t p : ℝ} {z : ℝ × ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1)
    (hz : z ∈ legalRatios) (hm : IsMinOn (allocationCost γ η t p) legalRatios z) :
    endpointDeriv γ (γ * η ^ 3) t p z.1 = 0 := by
  have hx : z.1 ∈ Ioo 0 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  obtain ⟨ha, hstat, _⟩ := attained_stationary hγ hη ht hp hz hm
  have hq := mul_pos hγ (pow_pos hη.1 3)
  rw [(transformed_slice_deriv ht hp hq.le hγ.le ha).deriv, depth_ratio ht hx] at hstat
  have hJ := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (sub_pos.mpr (ha.2.trans_le (depth_le_one _ _)))) ht.1
  exact (mul_eq_zero.mp hstat).resolve_right hJ.ne'

private theorem critical_endpoint_gradient {γ η t p : ℝ} (ht : t ∈ Ioc 0 1) :
    let v := criticalParameter t
    let c := critical t
    endpointDeriv γ (γ * η ^ 3) t p c =
      (8 - 2 * t) * γ * (1 - v ^ 2) / (1 - c) ^ 2 * (1 - η ^ 3 * threshold v) := by
  dsimp only
  have hc := critical_mem ht
  obtain ⟨hv, hv₂, he, _⟩ := critical_parameter ht
  have hv' : criticalParameter t ∈ Ioc 0 (5 / 7) :=
    ⟨hv, by nlinarith only [hv₂, sq_nonneg (criticalParameter t - 5 / 7)]⟩
  have hbase := critical_derivative_formula (γ := γ) (η := η) hv' hv₂
  dsimp only at hbase
  rw [← he] at hbase
  have hsub := endpoint_deriv_sub (γ := γ) (q := γ * η ^ 3) (t := t) (p₁ := 0) (p₂ := p) hc
  rw [(sign_discount ht hc).2.1.mpr rfl, mul_zero, sub_eq_zero] at hsub
  rw [← hsub, hbase]

private theorem curvature_in_ratio {γ η t p : ℝ} {opt : ℝ → ℝ × ℝ}
    (hγ : 0 < γ) (hη : η ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) (hp : p ∈ Ioo 0 1)
    (hopt : ∀ r ∈ Ioo 0 1, opt r ∈ legalRatios ∧
      IsMinOn (allocationCost γ η t r) legalRatios (opt r))
    (hstat : endpointDeriv γ (γ * η ^ 3) t p (opt p).1 = 0) :
    let q := γ * η ^ 3
    let x := (opt p).1
    let m := fun r => allocationCost γ η t r (opt r)
    0 < endpointSecond γ q t p x ∧
      -deriv (deriv m) p = q ^ 2 * discountDeriv t x ^ 2 / endpointSecond γ q t p x := by
  dsimp only
  have hz := (hopt p hp).1
  have hx : (opt p).1 ∈ Ioo 0 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  have ha := depth_mem ht hx
  have hJ := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (sub_pos.mpr (ha.2.trans_le (depth_le_one _ _)))) ht.1
  have hq := mul_pos hγ (pow_pos hη.1 3)
  obtain ⟨hH, hD⟩ :=
    stationary_ratio_derivatives hγ.le hq.le ht (Ioo_subset_Icc_self hp) hx hstat
  have hcurv := weighted_anchor_share_curvature hγ hη ht opt hopt p hp
  have hpos : 0 < deriv (deriv (transformedSlice γ (γ * η ^ 3) t p)) (depth t (opt p).1) := by
    simpa only [transformedSlice, depth, mul_one] using hcurv.2.2.2.1
  rw [hH] at hpos
  have hE := pos_of_mul_pos_left hpos (sq_nonneg _)
  have hm : deriv (deriv (fun r => allocationCost γ η t r (opt r))) p =
      -((γ * η ^ 3) ^ 2 * deriv (depthDiscount t) (depth t (opt p).1) ^ 2) /
        deriv (deriv (transformedSlice γ (γ * η ^ 3) t p)) (depth t (opt p).1) := by
    simpa only [transformedSlice, depthDiscount, depth, mul_one] using hcurv.2.2.2.2.2.1.deriv
  refine ⟨hE, ?_⟩
  rw [hm, hD, hH]
  field_simp [hJ.ne', hE.ne']
  ring

private theorem scale_ratio {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioc 0 1)
    (hv : Tendsto (fun n => criticalParameter (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => t n / criticalParameter (t n) ^ 2) atTop (𝓝 4) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hv.pow 2)).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_one] at h
  refine h.congr fun n => ?_
  obtain ⟨hv₀, _, ht', _⟩ := critical_parameter (ht n)
  change 4 * (1 - criticalParameter (t n) ^ 2) = t n / criticalParameter (t n) ^ 2
  apply (eq_div_iff (pow_ne_zero 2 hv₀.ne')).2
  rw [mul_right_comm]
  exact ht'.symm

private theorem scale_normalization {v t : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : ∀ n, 0 < t n) (h : Tendsto (fun n => t n / v n ^ 2) atTop (𝓝 4)) :
    Tendsto (fun n => v n ^ 7 / t n ^ ((7 : ℝ) / 2)) atTop (𝓝 (1 / 128)) := by
  have hout := h.rpow_const (p := (7 : ℝ) / 2) (Or.inl (by norm_num))
  have hfour : (4 : ℝ) ^ ((7 : ℝ) / 2) = 128 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [hfour] at hout
  rw [show (1 / 128 : ℝ) = (128 : ℝ)⁻¹ by norm_num]
  apply (hout.inv₀ (by norm_num)).congr
  intro n
  rw [Real.div_rpow (ht n).le (pow_nonneg (hv n).le _), inv_div,
    ← Real.rpow_natCast_mul (hv n).le]
  norm_num

/-- The joint small-scale limit of the second share derivative of the attained original cost. -/
theorem weighted_anchor_share_joint_saturation_curvature {γ : ℝ} (hγ : 0 < γ) :
    let readCost := fun input : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) =>
      allocationCost γ input.2.1 input.1 input.2.2.1 input.2.2.2
    let cost := fun t η r z => readCost (t, η, r, z)
    ∀ (t η p : ℕ → ℝ),
      (∀ n, t n ∈ Ioc 0 1) → (∀ n, η n ∈ Ioc 0 1) → (∀ n, p n ∈ Ioo 0 1) →
      Tendsto t atTop (𝓝 0) →
      let v := fun n => criticalParameter (t n)
      let δ := fun n => 1 - η n ^ 3 * threshold (v n)
      (∀ n, δ n ≠ 0) → Tendsto δ atTop (𝓝 0) →
      ∀ (opt : ℕ → ℝ → ℝ × ℝ),
        (∀ n, ∀ r ∈ Ioo 0 1,
          opt n r ∈ legalRatios ∧ IsMinOn (cost (t n) (η n) r) legalRatios (opt n r)) →
        let m := fun n r => cost (t n) (η n) r (opt n r)
        Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * v n ^ 7 * δ n ^ 2)) atTop
          (𝓝 (8 / 27)) ∧
        Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * t n ^ ((7 : ℝ) / 2) * δ n ^ 2)) atTop
          (𝓝 (1 / 432)) := by
  intro readCost cost t η p ht hη hp htlim v δ hδ hδlim opt hopt m
  let x := fun n => (opt n (p n)).1
  let c := fun n => critical (t n)
  let q := fun n => γ * η n ^ 3
  let C := fun n => (8 - 2 * t n) * γ * (1 - v n ^ 2) / (1 - c n) ^ 2
  let H := fun n => endpointSecond γ (q n) (t n) (p n)
  let D := fun n => discountSecond (t n)
  have hp' n := Ioo_subset_Icc_self (hp n)
  have hvpos n : 0 < v n := (critical_parameter (ht n)).1
  have hv : Tendsto v atTop (𝓝 0) := critical_parameter_tendsto htlim
  have hx n : x n ∈ Ioo 0 1 := by
    have hz := (hopt n (p n) (hp n)).1
    exact ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  have hc n : c n ∈ Ioo 0 1 := critical_mem (ht n)
  have hηv₃ := normalized_tolerance_cube ht htlim hδlim
  have hηv := normalized_tolerance (fun n => (hη n).1) hvpos hηv₃
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h : Tendsto (fun n => η n / v n * v n) atTop (𝓝 0) := by simpa using hηv.mul hv
    exact h.congr fun n => div_mul_cancel₀ _ (hvpos n).ne'
  have hqv : Tendsto (fun n => q n / (γ * v n ^ 3)) atTop (𝓝 (1 / 2)) := by
    refine hηv₃.congr fun n => ?_
    dsimp [q]
    rw [div_pow, mul_div_mul_left _ _ hγ.ne']
  have htv := scale_ratio ht hv
  have he : Tendsto (fun n => x n / η n) atTop (𝓝 ((2 : ℝ) ^ ((1 : ℝ) / 3))) := by
    apply optimizer_depth_limit (fun n => (hη n).1) (fun n => (ht n).1.le) hp' hηlim htlim
    filter_upwards [hηlim.eventually_lt_const (show (0 : ℝ) < 1 / 32 by norm_num)] with n hn
    exact (weighted_tolerance_expansion hγ (hη n).1 hn.le (ht n) (hp' n)
      (opt n (p n)) (hopt n (p n) (hp n)).1 (hopt n (p n) (hp n)).2).2.1
  have hxv : Tendsto (fun n => x n / v n) atTop (𝓝 1) := by
    have h := he.mul hηv
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow] at h
    refine h.congr fun n => ?_
    change x n / η n * (η n / v n) = x n / v n
    field_simp [(hη n).1.ne']
  have hcv : Tendsto (fun n => c n / v n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hv) (by norm_num)
    simp only [add_zero, div_one] at h
    refine h.congr fun n => ?_
    change 1 / (1 + v n) = (v n / (1 + v n)) / v n
    have hden : 1 + v n ≠ 0 := by linarith [hvpos n]
    field_simp [(hvpos n).ne', hden]
  have hclim : Tendsto c atTop (𝓝 0) := by
    have h : Tendsto (fun n => c n / v n * v n) atTop (𝓝 0) := by simpa using hcv.mul hv
    exact h.congr fun n => div_mul_cancel₀ _ (hvpos n).ne'
  have hClim : Tendsto (fun n => C n / γ) atTop (𝓝 8) := by
    have h1 := (tendsto_const_nhds (x := (8 : ℝ))).sub (htlim.const_mul 2)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hv.pow 2)
    have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hclim).pow 2
    have h := (h1.mul h2).div h3 (by norm_num)
    norm_num at h
    refine h.congr fun n => ?_
    dsimp [C]
    field_simp [hγ.ne']
  have hstat n : endpointDeriv γ (q n) (t n) (p n) (x n) = 0 :=
    endpoint_stationary hγ (hη n) (ht n) (hp' n) (hopt n (p n) (hp n)).1
      (hopt n (p n) (hp n)).2
  have hcrit n : endpointDeriv γ (q n) (t n) (p n) (c n) = C n * δ n :=
    critical_endpoint_gradient (ht n)
  have hdisc n : discountDeriv (t n) (c n) = 0 := (sign_discount (ht n) (hc n)).2.1.mpr rfl
  have hne n : c n ≠ x n := by
    intro heq
    have hC : 0 < C n := by
      have ht' : 0 < 8 - 2 * t n := by linarith [(ht n).2]
      have hv' : 0 < 1 - v n ^ 2 := by linarith [(critical_parameter (ht n)).2.1]
      have hc' := sub_pos.mpr (hc n).2
      dsimp [C]
      positivity
    exact (mul_ne_zero hC.ne' (hδ n)) ((hcrit n).symm.trans (heq ▸ hstat n))
  have hseg (n : ℕ) {u : ℝ} (hu : u ∈ Icc (min (c n) (x n)) (max (c n) (x n))) :
      u ∈ Ioo (0 : ℝ) 1 :=
    ⟨(lt_min (hc n).1 (hx n).1).trans_le hu.1,
      hu.2.trans_lt (max_lt (hc n).2 (hx n).2)⟩
  choose y hy hsec using fun n => on_secant (hne n)
    (fun u hu => endpoint_second (γ := γ) (q := q n) (p := p n) (ht n) (hseg n hu))
  choose z hz hdsec using fun n => on_secant (hne n)
    (fun u hu => discount_second (t := t n) (hseg n hu))
  have hyv := tendsto_segment_ratio hvpos hcv hxv hy
  have hzv := tendsto_segment_ratio hvpos hcv hxv hz
  have hHy := (normalized_hessians hγ hvpos (fun n => hseg n (hy n)) ht hp'
    hv htlim hyv htv hqv).1
  have hDz := (normalized_hessians hγ hvpos (fun n => hseg n (hz n)) ht hp'
    hv htlim hzv htv hqv).2
  have hHx := (normalized_hessians hγ hvpos hx ht hp' hv htlim hxv htv hqv).1
  have hdiff : Tendsto (fun n => (x n - c n) / (v n * δ n)) atTop (𝓝 (-1 / 3)) := by
    have h := hClim.neg.div hHy (by norm_num)
    rw [show -(8 : ℝ) / 24 = -1 / 3 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [hHy.eventually_ne (by norm_num : (24 : ℝ) ≠ 0)] with n hn
    have he := hsec n
    rw [hstat n, hcrit n, zero_sub] at he
    change -(C n * δ n) = H n (y n) * (x n - c n) at he
    have hH : H n (y n) ≠ 0 := by
      intro hz
      apply hn
      change v n * H n (y n) / γ = 0
      rw [hz, mul_zero, zero_div]
    change -(C n / γ) / (v n * H n (y n) / γ) = (x n - c n) / (v n * δ n)
    rw [neg_div, div_div_div_cancel_right₀ hγ.ne']
    apply (div_eq_div_iff (mul_ne_zero (hvpos n).ne' hH) (mul_ne_zero (hvpos n).ne' (hδ n))).2
    linear_combination v n * he
  have hslope : Tendsto (fun n => discountDeriv (t n) (x n) / δ n) atTop (𝓝 (-16 / 3)) := by
    have h := hDz.mul hdiff
    rw [show (16 : ℝ) * (-1 / 3) = -16 / 3 by norm_num] at h
    refine h.congr fun n => ?_
    have he := hdsec n
    rw [hdisc n, sub_zero] at he
    rw [he]
    change v n * D n (z n) * ((x n - c n) / (v n * δ n)) = D n (z n) * (x n - c n) / δ n
    field_simp [(hvpos n).ne', hδ n]
  have huv : Tendsto (fun n => -deriv (deriv (m n)) (p n) / (γ * v n ^ 7 * δ n ^ 2))
      atTop (𝓝 (8 / 27)) := by
    have h := ((hqv.pow 2).mul (hslope.pow 2)).div hHx (by norm_num)
    rw [show (1 / 2 : ℝ) ^ 2 * (-16 / 3) ^ 2 / 24 = 8 / 27 by norm_num] at h
    apply h.congr
    intro n
    obtain ⟨hH, hm⟩ := curvature_in_ratio hγ (hη n) (ht n) (hp n) (hopt n) (hstat n)
    exact (normalized_curvature_arithmetic hγ.ne' (hvpos n).ne' (hδ n) hH.ne' hm).symm
  refine ⟨huv, ?_⟩
  have htpos n := (ht n).1
  have h := huv.mul (scale_normalization hvpos htpos htv)
  rw [show (8 / 27 : ℝ) * (1 / 128) = 1 / 432 by norm_num] at h
  refine h.congr fun n => ?_
  change -deriv (deriv (m n)) (p n) / (γ * v n ^ 7 * δ n ^ 2) *
      (v n ^ 7 / t n ^ ((7 : ℝ) / 2)) = _
  field_simp [hγ.ne', (hvpos n).ne', hδ n, (Real.rpow_pos_of_pos (htpos n) _).ne']

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature
