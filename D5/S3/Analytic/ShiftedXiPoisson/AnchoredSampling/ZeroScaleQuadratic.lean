/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleQuadratic
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleQuadratic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Basic]
   utility: none
   digest: The attained sharp anchored gap has an exact second-order endpoint coefficient. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic

/-! Omega original.

The second-order scale expansion of the sharp normalized gap for three anchored readings.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleQuadratic

open AnchoredOptimalSampling (threeDesignCost)
open AnchoredSamplingUniqueness (legalRatios normalizedCost normalizedCost_strictConvex
  normalize_minimizer)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient scale_gap_quotient_unique)
open AnchoredSamplingZeroGap (gap_zero_sub_value optimizer_limits_at_zero)
open AnchoredSampling.ZeroScaleSlope (endpointFactor scaleDifference cost_endpoint_factor cost_scale_difference
  endpoint_factor_continuous anchor_slope)
open AnchoredSampling.QuotientMinimizerSlope (quotient_minimizer_right_slope)
open AnchoredSamplingQuadratic (original_minimizer_sharp_quadratic)

private noncomputable def s : ℝ := Real.sqrt 3
private noncomputable def a₀ : ℝ := 2 / 3
private noncomputable def b₀ : ℝ := 1 / s
private noncomputable def d₀ : ℝ := b₀ - a₀
private noncomputable def k₀ : ℝ := 81 / 2 + 27 * s
private noncomputable def L : ℝ := -39 / 8 - 17 / 4 * s
private noncomputable def Q : ℝ := -1373 / 1152 - 101 / 144 * s
private noncomputable def α : ℝ := 5 / 324
private noncomputable def β : ℝ := (2 * s - 3) / 81
private noncomputable def γ : ℝ := 199 / 23328

private theorem s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
private theorem s_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem s_cube : s ^ 3 = 3 * s := by linear_combination s * s_sq
private theorem s_fourth : s ^ 4 = 9 := by linear_combination (s ^ 2 + 3) * s_sq
private theorem s_fifth : s ^ 5 = 9 * s := by linear_combination (s ^ 3 + 3 * s) * s_sq
private theorem s_lt_two : s < 2 := by nlinarith only [s_pos, s_sq]
private theorem b₀_eq : b₀ = s / 3 := by
  unfold b₀
  apply (div_eq_iff s_pos.ne').2
  nlinarith only [s_sq]

private theorem a₀_mem : a₀ ∈ Ioo 0 1 := by norm_num [a₀]

private theorem b₀_lt_a₀ : b₀ < a₀ := by
  rw [b₀_eq]
  unfold a₀
  linarith only [s_lt_two]

private theorem b₀_mem : b₀ ∈ Ioo 0 1 :=
  ⟨one_div_pos.mpr s_pos, b₀_lt_a₀.trans a₀_mem.2⟩

private theorem inv_b₀ : b₀⁻¹ = s := by
  simp [b₀]

private theorem inv_one_sub_b₀ : (1 - b₀)⁻¹ = (3 + s) / 2 := by
  rw [← one_div]
  apply (div_eq_iff (sub_pos.mpr b₀_mem.2).ne').2
  rw [b₀_eq]
  linear_combination (1 / 6 : ℝ) * s_sq

private noncomputable def H (r : ℝ) : ℝ :=
  3 * ((27 + 18 * s) * r + 9) / (2 * (r ^ 2 * (1 - r)))

private noncomputable def V (t r : ℝ) : ℝ :=
  -1 / (2 * (1 + Real.sqrt (1 - t * r)) ^ 2 * (1 - r))

private noncomputable def J (r u : ℝ) : ℝ :=
  3 / (4 * r * u) - 1 / (2 * (1 - r) * (1 - u))

private theorem endpoint_remainder {r : ℝ} (hr : r ∈ Ioo 0 1) (hne : r ≠ a₀) :
    endpointFactor r - k₀ = (r - b₀) ^ 2 * H r := by
  have h := gap_zero_sub_value hr hne
  change quadraticGapQuotient (normalizedCost 0) a₀ r - k₀ =
    (s * r - 1) ^ 2 * ((27 + 18 * s) * r + 9) / (2 * (r ^ 2 * (1 - r))) at h
  have hcost : normalizedCost 0 r - normalizedCost 0 a₀ =
      (r - a₀) ^ 2 * endpointFactor r := cost_endpoint_factor hr
  rw [quadraticGapQuotient, ite_eq_right hne, hcost,
    mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))] at h
  have hs : s * b₀ = 1 := by
    unfold b₀
    field_simp [s_pos.ne']
  have hrad : s * r - 1 = s * (r - b₀) := by linear_combination hs
  rw [h, hrad, mul_pow, s_sq]
  unfold H
  ring

private theorem scale_remainder {t r : ℝ} (ht : t ∈ Ioc 0 1) (hr : r ∈ Ioo 0 1) :
    scaleDifference t r - scaleDifference 0 r = t * V t r := by
  let w := Real.sqrt (1 - t * r)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hw₁ : 1 + w ≠ 0 := by linarith only [hw₀]
  have hw₂ : w ^ 2 = 1 - t * r :=
    Real.sq_sqrt (sub_nonneg.mpr ((mul_le_of_le_one_left hr.1.le ht.2).trans hr.2.le))
  have hr₁ : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  simp only [scaleDifference, V, zero_mul, sub_zero, Real.sqrt_one]
  change -1 / ((1 + w) * r * (1 - r)) - 1 / (4 * r) -
    (-1 / ((1 + 1) * r * (1 - r)) - 1 / (4 * r)) =
      t * (-1 / (2 * (1 + w) ^ 2 * (1 - r)))
  field_simp [hr.1.ne', hr₁, hw₁]
  nlinarith only [hw₂]

private theorem radial_remainder {r u : ℝ} (hr : r ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    scaleDifference 0 r - scaleDifference 0 u = (r - u) * J r u := by
  simp only [scaleDifference, J, zero_mul, sub_zero, Real.sqrt_one]
  field_simp [hr.1.ne', hu.1.ne', (sub_pos.mpr hr.2).ne', (sub_pos.mpr hu.2).ne']
  ring

private theorem first_order_cancellation :
    2 * k₀ * d₀ * α + (scaleDifference 0 b₀ - scaleDifference 0 a₀) = L * d₀ ^ 2 := by
  have hSb : scaleDifference 0 b₀ = -3 / 4 - s := by
    simp only [scaleDifference, zero_mul, sub_zero, Real.sqrt_one, div_eq_mul_inv, mul_inv_rev,
      inv_b₀, inv_one_sub_b₀]
    linear_combination -(1 / 4 : ℝ) * s_sq
  have hSa : scaleDifference 0 a₀ = -21 / 8 := by norm_num [scaleDifference, a₀]
  rw [hSb, hSa]
  simp only [d₀, b₀_eq, a₀, k₀, α, L]
  ring_nf
  simp only [s_cube, s_sq]
  ring

private noncomputable def numerator (t a b x y z : ℝ) : ℝ :=
  (b - a₀) ^ 2 * y ^ 2 * H b - x ^ 2 * (k₀ + endpointFactor a) +
    2 * k₀ * (y * x + d₀ * z) + (V t b - V t a) +
    y * J b b₀ - x * J a a₀ - L * (y - x) * ((b - a) + d₀)

private theorem expansion {t a b : ℝ} (ht : t ∈ Ioc 0 1) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hba : b ≠ a) (hb₀ : b ≠ a₀) :
    (quadraticGapQuotient (normalizedCost t) a b - k₀ - L * t) / t ^ 2 =
      numerator t a b ((a - a₀) / t) ((b - b₀) / t) (((a - a₀) - α * t) / t ^ 2) /
        (b - a) ^ 2 := by
  let x := (a - a₀) / t
  let y := (b - b₀) / t
  let z := ((a - a₀) - α * t) / t ^ 2
  let d := b - a
  let gap := quadraticGapQuotient (normalizedCost t) a b
  have ht₂ := pow_ne_zero 2 ht.1.ne'
  have hd₂ : d ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hba)
  have hx : a - a₀ = t * x := by dsimp [x]; field_simp [ht.1.ne']
  have hy : b - b₀ = t * y := by dsimp [y]; field_simp [ht.1.ne']
  have hz : (a - a₀) - α * t = t ^ 2 * z := by dsimp [z]; field_simp [ht.1.ne']
  have hq : gap * d ^ 2 = normalizedCost t b - normalizedCost t a := by
    dsimp [gap, d]
    rw [quadraticGapQuotient, ite_eq_right hba, div_mul_cancel₀ _ hd₂]
  have hgap :
      (gap - k₀ - L * t) * d ^ 2 =
        (b - a₀) ^ 2 * (b - b₀) ^ 2 * H b -
          (a - a₀) ^ 2 * (k₀ + endpointFactor a) +
          2 * k₀ * (b - a₀) * (a - a₀) +
          t * (scaleDifference t b - scaleDifference t a) - L * t * d ^ 2 := by
    have hcost (r : ℝ) (hr : r ∈ Ioo 0 1) : normalizedCost 0 r - normalizedCost 0 a₀ =
        (r - a₀) ^ 2 * endpointFactor r := cost_endpoint_factor hr
    dsimp [d] at hq ⊢
    linear_combination hq + cost_scale_difference ht hb - cost_scale_difference ht ha +
      hcost b hb - hcost a ha +
      (b - a₀) ^ 2 * endpoint_remainder hb hb₀
  have hscale :
      scaleDifference t b - scaleDifference t a =
        scaleDifference 0 b₀ - scaleDifference 0 a₀ +
          t * (V t b - V t a + y * J b b₀ - x * J a a₀) := by
    linear_combination scale_remainder ht hb - scale_remainder ht ha +
      radial_remainder hb b₀_mem - radial_remainder ha a₀_mem +
      J b b₀ * hy - J a a₀ * hx
  have hcross :
      2 * k₀ * (b - a₀) * (a - a₀) =
        t ^ 2 * (2 * k₀ * (y * x + d₀ * z)) + t * (2 * k₀ * d₀ * α) := by
    calc
      _ = 2 * k₀ * ((b - b₀) * (a - a₀) + d₀ * (a - a₀)) := by unfold d₀; ring
      _ = _ := by
        rw [show (b - b₀) * (a - a₀) = t ^ 2 * (y * x) by rw [hy, hx]; ring]
        linear_combination (2 * k₀ * d₀) * hz
  have hden : d ^ 2 - d₀ ^ 2 = t * (y - x) * (d + d₀) := by
    unfold d d₀
    linear_combination (b - a + (b₀ - a₀)) * hy - (b - a + (b₀ - a₀)) * hx
  have hnum : (gap - k₀ - L * t) * d ^ 2 = t ^ 2 * numerator t a b x y z := by
    rw [hgap, hcross, hscale, hx, hy]
    unfold numerator
    linear_combination t * first_order_cancellation - (L * t) * hden
  change (gap - k₀ - L * t) / t ^ 2 = numerator t a b x y z / d ^ 2
  apply (div_eq_div_iff ht₂ hd₂).2
  simpa only [mul_comm (numerator t a b x y z)] using hnum

private theorem H_continuous {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ContinuousAt H r := by
  have h : 2 * (r ^ 2 * (1 - r)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hr.1.ne') (sub_pos.mpr hr.2).ne')
  unfold H
  fun_prop

private theorem V_continuous {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ContinuousAt (fun p : ℝ × ℝ => V p.1 p.2) (0,r) := by
  have h : 2 * (1 + Real.sqrt (1 - (0 : ℝ) * r)) ^ 2 * (1 - r) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_pos.mpr hr.2).ne'
  unfold V
  fun_prop

private theorem J_continuous {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ContinuousAt (fun r => J r u) u := by
  have h₁ : 4 * u * u ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu.1.ne') hu.1.ne'
  have h₂ : 2 * (1 - u) * (1 - u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_pos.mpr hu.2).ne') (sub_pos.mpr hu.2).ne'
  unfold J
  fun_prop

private theorem H_b₀ : H b₀ = 243 + 243 / 2 * s := by
  simp only [H, div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_b₀, inv_one_sub_b₀]
  rw [b₀_eq]
  ring_nf
  simp only [s_fifth, s_fourth, s_cube, s_sq]
  ring

private theorem V_b₀ : V 0 b₀ = -(3 + s) / 16 := by
  simp only [V, zero_mul, sub_zero, Real.sqrt_one, div_eq_mul_inv, mul_inv_rev, inv_one_sub_b₀]
  ring

private theorem J_b₀ : J b₀ b₀ = 3 / 4 - 3 / 4 * s := by
  simp only [J, div_eq_mul_inv, mul_inv_rev, inv_b₀, inv_one_sub_b₀]
  ring_nf
  simp only [s_sq]
  ring

private theorem exact_coefficient : numerator 0 a₀ b₀ α β γ / d₀ ^ 2 = Q := by
  have hd : d₀ ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr b₀_lt_a₀.ne)
  rw [div_eq_iff hd]
  unfold numerator
  rw [H_b₀, V_b₀, J_b₀]
  have hK : endpointFactor a₀ = 729 / 8 := by norm_num [endpointFactor, a₀]
  have hV : V 0 a₀ = -3 / 8 := by norm_num [V, a₀]
  have hJ : J a₀ a₀ = -45 / 16 := by norm_num [J, a₀]
  rw [hK, hV, hJ]
  simp only [d₀, b₀_eq, a₀, k₀, L, Q, α, β, γ]
  ring_nf
  simp only [s_fifth, s_fourth, s_cube, s_sq]
  ring

private theorem anchor_quadratic {a : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1,
      a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t)) :
    Tendsto (fun t => ((a t - a₀) - α * t) / t ^ 2) (𝓝[Ioc 0 1] 0) (𝓝 γ) := by
  let z (t : ℝ) : ℝ × ℝ := (a t, 1)
  have hz : ∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t) := by
    intro t ht
    obtain ⟨c, hc, hopt, _⟩ := scale_gap_quotient_unique ht
    have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
    have hcm := normalize_minimizer ht hc' ((hopt (c, 1)).mpr rfl).2
    have he := (normalizedCost_strictConvex ht).eq_of_isMinOn (ha t ht).2 hcm (ha t ht).1 hc'
    exact (hopt (z t)).mpr (congrArg (fun v : ℝ => (v, (1 : ℝ))) he)
  exact (original_minimizer_sharp_quadratic z hz).2.1.mono_left
    (nhdsWithin_mono _ Ioc_subset_Ioi_self)

/-- The second-order limit of the attained normalized gap. -/
theorem gap_coefficient_right_quadratic :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      Tendsto (fun t =>
        (quadraticGapQuotient (profile t) (a t) (b t) - (81 / 2 + 27 * Real.sqrt 3) -
          (-39 / 8 - 17 / 4 * Real.sqrt 3) * t) / t ^ 2)
        (𝓝[Ioc 0 1] 0) (𝓝 (-1373 / 1152 - 101 / 144 * Real.sqrt 3)) := by
  dsimp only
  intro a b ha hb
  let l := 𝓝[Ioc (0 : ℝ) 1] 0
  let x (t : ℝ) := (a t - a₀) / t
  let y (t : ℝ) := (b t - b₀) / t
  let z (t : ℝ) := ((a t - a₀) - α * t) / t ^ 2
  obtain ⟨hA, hB, _⟩ := optimizer_limits_at_zero a b ha hb
  have hA : Tendsto a l (𝓝 a₀) := hA
  have hB : Tendsto b l (𝓝 b₀) := hB
  have hT : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hX : Tendsto x l (𝓝 α) := anchor_slope ha
  have hY : Tendsto y l (𝓝 β) := quotient_minimizer_right_slope a b ha hb
  have hZ : Tendsto z l (𝓝 γ) := anchor_quadratic ha
  have hH := (H_continuous b₀_mem).tendsto.comp hB
  have hK := (endpoint_factor_continuous a₀_mem).tendsto.comp hA
  have hVB := (V_continuous b₀_mem).tendsto.comp (hT.prodMk_nhds hB)
  have hVA := (V_continuous a₀_mem).tendsto.comp (hT.prodMk_nhds hA)
  have hJB := (J_continuous b₀_mem).tendsto.comp hB
  have hJA := (J_continuous a₀_mem).tendsto.comp hA
  have hD : Tendsto (fun t => b t - a t) l (𝓝 d₀) := hB.sub hA
  have hnum : Tendsto (fun t => numerator t (a t) (b t) (x t) (y t) (z t)) l
      (𝓝 (numerator 0 a₀ b₀ α β γ)) := by
    unfold numerator
    exact (((((((((hB.sub_const a₀).pow 2).mul (hY.pow 2)).mul hH).sub
      ((hX.pow 2).mul (hK.const_add k₀))).add
      (((hY.mul hX).add (hZ.const_mul d₀)).const_mul (2 * k₀))).add
      (hVB.sub hVA)).add (hY.mul hJB)).sub (hX.mul hJA)).sub
      (((hY.sub hX).const_mul L).mul (hD.add_const d₀))
  have hfull := hnum.div (hD.pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr b₀_lt_a₀.ne))
  rw [exact_coefficient] at hfull
  apply hfull.congr'
  have hmem : ∀ᶠ t in l, t ∈ Ioc (0 : ℝ) 1 := self_mem_nhdsWithin
  have hsep := hB.eventually_lt hA b₀_lt_a₀
  have hleft := hB.eventually_lt (tendsto_const_nhds (x := a₀)) b₀_lt_a₀
  filter_upwards [hmem, hsep, hleft] with t ht hba hb0
  exact (expansion ht (ha t ht).1 (hb t ht).1 hba.ne hb0.ne).symm

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleQuadratic
