/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform logarithmic integral expansion for measurable weights between zero and one. -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real MeasureTheory Set intervalIntegral Filter
open scoped Topology
noncomputable section

namespace Hyman

private theorem exp_nineteen_lower : (50 : ℝ) * 38^4 < exp 19 := by
  calc
    _ < (8 / 3 : ℝ)^19 := by norm_num
    _ ≤ (exp 1)^19 := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem exp_half_lower {W : ℝ} (hW : 38 ≤ W) : 500000 ≤ exp (W / 2) :=
  (show (500000 : ℝ) ≤ 50 * 38^4 by norm_num).trans
    (exp_nineteen_lower.le.trans (Real.exp_le_exp.mpr (by linarith)))

theorem fourth_mul_exp_neg_half {W : ℝ} (hW : 38 ≤ W) : W^4 * exp (-W / 2) ≤ 1 / 50 := by
  have hr : W / 38 ≤ exp ((W - 38) / 38) := by
    linarith [Real.add_one_le_exp ((W - 38) / 38)]
  have hp : (W / 38)^4 ≤ (exp ((W - 38) / 38))^4 := by gcongr
  rw [← Real.exp_nat_mul] at hp
  have he : exp ((4 : ℕ) * ((W - 38) / 38)) ≤ exp ((W - 38) / 2) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h : W^4 ≤ 38^4 * exp ((W - 38) / 2) := by
    have hh := hp.trans he
    rw [div_pow, div_le_iff₀ (by norm_num)] at hh
    linarith
  calc
    _ ≤ (38^4 * exp ((W - 38) / 2)) * exp (-W / 2) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = 38^4 / exp 19 := by
      rw [mul_assoc, ← Real.exp_add, show (W - 38) / 2 + -W / 2 = -19 by ring,
        Real.exp_neg, div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (exp_pos _)).2 (by linarith [exp_nineteen_lower])

private def logSqPrimitive (x : ℝ) : ℝ := x * ((log x)^2 - 2 * log x + 2)

private theorem logSqDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logSqPrimitive ((log x)^2) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have h := (hasDerivAt_id x).mul (((hl.pow 2).sub (hl.const_mul 2)).add_const 2)
  change HasDerivAt logSqPrimitive
    (1 * ((log x)^2 - 2 * log x + 2) + x * (2 * log x ^ (2 - 1) * x⁻¹ - 2 * x⁻¹)) x at h
  convert h using 1
  norm_num
  field_simp
  ring

private theorem logSqLimit : Tendsto logSqPrimitive (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)
  have h₁ : Tendsto (fun x : ℝ ↦ x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, mul_comm] using
      tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one
  have h₂ : Tendsto (fun x : ℝ ↦ x * (log x)^2) (𝓝[>] 0) (𝓝 0) := by
    have hp := h.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hp
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le, mul_comm]
  have h₃ : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₄ := (h₂.sub (h₁.const_mul 2)).add (h₃.const_mul 2)
  convert h₄ using 1
  · ext x
    unfold logSqPrimitive
    ring
  · ring

private theorem logSqIntegrable {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ ↦ (log x)^2) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  let l := 𝓝[>] (0 : ℝ)
  have hi (x : ℝ) (hx : 0 < x) : IntegrableOn (fun u ↦ (log u)^2) (Ioc x b) := by
    by_cases hxb : x ≤ b
    · apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
      intro u hu
      have hn := (hx.trans_le hu.1).ne'
      fun_prop
    · simp [Ioc_eq_empty (fun h ↦ hxb h.le)]
  have hlim : ∀ᶠ x in l, |logSqPrimitive x - 0| < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp logSqLimit).eventually_lt_const zero_lt_one
  have hsub : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) b := Ioo_mem_nhdsGT hb
  have hbnd : ∀ᶠ x in l, (∫ u in Ioc x b, ‖(log u)^2‖) ≤ logSqPrimitive b + 1 := by
    filter_upwards [hlim, hsub] with x hx hs
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log _))]
    rw [← integral_of_le hs.2.le]
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).2 (hi x hs.1)
    rw [integral_eq_sub_of_hasDerivAt (f := logSqPrimitive) _ hint]
    · linarith [(abs_lt.mp hx).1]
    · rw [uIcc_of_le hs.2.le]
      exact fun u hu ↦ logSqDeriv (hs.1.trans_le hu.1)
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (a := fun x : ℝ ↦ if 0 < x then x else b) (l := l) (I := logSqPrimitive b + 1)
  · intro x
    split_ifs with hx
    · exact hi x hx
    · exact hi b hb
  · apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [hx]
  · filter_upwards [hbnd, hsub] with x hx hs
    simpa [hs.1] using hx

private theorem integral_log_sq : ∫ x in (0 : ℝ)..1, (log x)^2 = 2 := by
  have hb : Tendsto logSqPrimitive (𝓝[<] (1 : ℝ)) (𝓝 (logSqPrimitive 1)) :=
    (logSqDeriv (x := 1) one_pos).continuousAt.continuousWithinAt
  have h := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ logSqDeriv hx.1) (logSqIntegrable one_pos) logSqLimit hb
  simpa [logSqPrimitive] using h

/-- The normalized logarithmic integral, with zeroth and first logarithmic moments.
The cutoff is represented as `exp W`. -/
theorem normalizedIntegralExpansion {W : ℝ} (hW : 38 ≤ W) {w : ℝ → ℝ}
    (hw : Measurable w) (hw₀ : ∀ u, 0 ≤ w u) (hw₁ : ∀ u, w u ≤ 1) :
    |W * (∫ u in (2 / exp W)..1, w u / log (exp W * u)) -
      (∫ u in (0 : ℝ)..1, w u) -
      (∫ u in (0 : ℝ)..1, w u * (-log u)) / W| ≤ (9 / 2) / W^2 := by
  let a := 2 / exp W
  let c := exp (-W / 2)
  let F : ℝ → ℝ := fun u ↦ W * (w u / log (exp W * u))
  let G : ℝ → ℝ := fun u ↦ w u * (1 + (-log u) / W)
  have hWp : 0 < W := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hcp : 0 < c := exp_pos _
  have hc : c ≤ 1 := by dsimp [c]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hac : a ≤ c := by
    apply (div_le_iff₀ (exp_pos _)).2
    dsimp [c]
    rw [← Real.exp_add, show -W / 2 + W = W / 2 by ring]
    exact (by norm_num : (2 : ℝ) ≤ 500000).trans (exp_half_lower hW)
  have hclog : log c = -W / 2 := Real.log_exp _
  have hFlog (u : ℝ) (hu : a ≤ u) : (1 / 2 : ℝ) < log (exp W * u) := by
    refine (show (1 / 2 : ℝ) < log 2 by linarith [log_two_gt_d9]).trans_le ?_
    apply Real.log_le_log (by norm_num)
    calc
      2 = exp W * a := by dsimp [a]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (exp_pos _).le
  have hwInt {x y : ℝ} (hxy : x ≤ y) : IntervalIntegrable w volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact (integrableOn_const (C := (1 : ℝ)) (measure_Ioc_lt_top.ne)).mono'
      hw.aestronglyMeasurable (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ u)]; exact hw₁ u)
  have int_mul_w {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
      (hf : IntervalIntegrable f volume x y) (hm : Measurable f) :
      IntervalIntegrable (fun u ↦ w u * f u) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy] at hf ⊢
    exact hf.norm.mono' (hw.mul hm).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [norm_mul, Real.norm_eq_abs (w u), abs_of_nonneg (hw₀ u)]
      exact mul_le_of_le_one_left (norm_nonneg (f u)) (hw₁ u))
  have hfi {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable F volume x y := by
    have hh : ContinuousOn (fun u ↦ (log (exp W * u))⁻¹) (uIcc x y) := by
      rw [uIcc_of_le hxy]
      intro u hu
      have h₁ : exp W * u ≠ 0 := (mul_pos (exp_pos _) (ha.trans_le (hx.trans hu.1))).ne'
      have h₂ : log (exp W * u) ≠ 0 := (lt_trans (by norm_num) (hFlog u (hx.trans hu.1))).ne'
      fun_prop
    simpa only [F, div_eq_mul_inv] using
      (int_mul_w hxy hh.intervalIntegrable (((measurable_const.mul measurable_id).log).inv)).const_mul W
  have hgi {x y : ℝ} (hxy : x ≤ y) : IntervalIntegrable G volume x y :=
    int_mul_w hxy (intervalIntegrable_const.add (intervalIntegrable_log'.neg.div_const W))
      (measurable_const.add (Real.measurable_log.neg.div_const _))
  have posF (u : ℝ) (hu : a ≤ u) : 0 ≤ F u := by
    dsimp [F]
    exact mul_nonneg hWp.le (div_nonneg (hw₀ _) (by linarith [hFlog u hu]))
  have upF (u : ℝ) (hu : a ≤ u) : F u ≤ 2 * W := by
    dsimp [F]
    have hh := hFlog u hu
    have hh' : w u / log (exp W * u) ≤ 2 :=
      (div_le_iff₀ (by linarith)).2 (by linarith [hw₁ u])
    nlinarith only [mul_le_mul_of_nonneg_left hh' hWp.le]
  have posG (u : ℝ) (hu : u ∈ Icc 0 1) : 0 ≤ 1 + (-log u) / W := by
    have hl : 0 ≤ -log u := neg_nonneg.mpr (Real.log_nonpos hu.1 hu.2)
    positivity
  have tailF : |∫ u in a..c, F u| ≤ 2 * W * c := by
    rw [abs_of_nonneg (integral_nonneg hac fun u hu ↦ posF u hu.1)]
    calc
      _ ≤ ∫ _ in a..c, 2 * W :=
        integral_mono_on hac (hfi le_rfl hac) intervalIntegrable_const (fun u hu ↦ upF u hu.1)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        nlinarith [mul_nonneg ha.le hWp.le]
  have tailG : |∫ u in (0 : ℝ)..c, G u| ≤ 2 * c := by
    have hpos (u : ℝ) (hu : u ∈ Icc 0 c) := posG u ⟨hu.1, hu.2.trans hc⟩
    rw [abs_of_nonneg (integral_nonneg hcp.le fun u hu ↦ mul_nonneg (hw₀ u) (hpos u hu))]
    calc
      _ ≤ ∫ u in (0 : ℝ)..c, 1 + (-log u) / W :=
        integral_mono_on hcp.le (hgi hcp.le)
          (intervalIntegrable_const.add (intervalIntegrable_log'.neg.div_const W))
          (fun u hu ↦ mul_le_of_le_one_left (hpos u hu) (hw₁ u))
      _ ≤ _ := by
        have h := integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun u ↦ (-log u) / W)
          (a := 0) (b := c) intervalIntegrable_const (intervalIntegrable_log'.neg.div_const W)
        rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
          intervalIntegral.integral_div, intervalIntegral.integral_neg, integral_log_from_zero, hclog]
        rw [show 2 * c = c + c by ring]
        apply (add_le_add_iff_left c).2
        apply (div_le_iff₀ hWp).2
        nlinarith [mul_nonneg hcp.le (show 0 ≤ W - 2 by linarith)]
  have bulk : |∫ u in c..1, F u - G u| ≤ 4 / W^2 := by
    have hpoint (u : ℝ) (hu : u ∈ Icc c 1) :
        |F u - G u| ≤ (2 / W^2) * (log u)^2 := by
      have hup : 0 < u := hcp.trans_le hu.1
      have hl : W / 2 ≤ W + log u := by
        linarith [Real.log_le_log hcp hu.1, hclog]
      have hden : 0 < W + log u := by linarith
      have he : F u - G u = w u * (log u)^2 / (W * (W + log u)) := by
        dsimp [F, G]
        rw [Real.log_mul (exp_pos _).ne' hup.ne', Real.log_exp]
        field_simp
        ring
      rw [he, abs_of_nonneg (div_nonneg (mul_nonneg (hw₀ u) (sq_nonneg _)) (mul_pos hWp hden).le), div_le_iff₀ (mul_pos hWp hden)]
      have ha₁ := mul_le_of_le_one_left (sq_nonneg (log u)) (hw₁ u)
      have ha₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg (log u))
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right ha₁ hWp.le, ha₂]
    have hsq : IntervalIntegrable (fun u ↦ (log u)^2) volume c 1 :=
      (logSqIntegrable one_pos).mono_set (by
        rw [uIcc_of_le hc, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left hcp.le)
    calc
      _ ≤ ∫ u in c..1, |F u - G u| := abs_integral_le_integral_abs hc
      _ ≤ ∫ u in c..1, (2 / W^2) * (log u)^2 :=
        integral_mono_on hc ((hfi hac hc).sub (hgi hc)).abs (hsq.const_mul _) hpoint
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        have hx := integral_nonneg hcp.le (μ := volume) (f := fun u ↦ (log u)^2) (fun _ _ ↦ sq_nonneg _)
        have hh := integral_add_adjacent_intervals (logSqIntegrable hcp) hsq
        rw [integral_log_sq] at hh
        calc
          _ ≤ (2 / W^2) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
  have hFG : (∫ u in a..1, F u) - (∫ u in (0 : ℝ)..1, G u) =
      (∫ u in a..c, F u) - (∫ u in (0 : ℝ)..c, G u) + (∫ u in c..1, F u - G u) := by
    rw [integral_sub (hfi hac hc) (hgi hc)]
    linarith [integral_add_adjacent_intervals (hfi le_rfl hac) (hfi hac hc),
      integral_add_adjacent_intervals (hgi hcp.le) (hgi hc)]
  have hg : (∫ u in (0 : ℝ)..1, G u) =
      (∫ u in (0 : ℝ)..1, w u) + (∫ u in (0 : ℝ)..1, w u * (-log u)) / W := by
    simp only [G, mul_add, mul_one, ← mul_div_assoc]
    have hint : IntervalIntegrable (fun u : ℝ ↦ (w u * -log u) / W) volume 0 1 :=
      (int_mul_w (f := fun u ↦ -log u) zero_le_one intervalIntegrable_log'.neg
        Real.measurable_log.neg).div_const W
    rw [integral_add (hwInt zero_le_one) hint, intervalIntegral.integral_div]
  have ht : 2 * W * c + 2 * c ≤ (1 / 2) / W^2 := by
    have h := fourth_mul_exp_neg_half hW
    change W^4 * c ≤ _ at h
    apply (le_div_iff₀ (sq_pos_of_pos hWp)).2
    have hh : (2 * W + 2) * W^2 ≤ W^4 := by
      have h' : 2 * W + 2 ≤ W^2 := by nlinarith [sq_nonneg (W - 38)]
      nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg W)]
    calc
      _ = ((2 * W + 2) * W^2) * c := by ring
      _ ≤ W^4 * c := mul_le_mul_of_nonneg_right hh hcp.le
      _ ≤ 1 / 50 := h
      _ ≤ _ := by norm_num
  have hfin : |(∫ u in a..1, F u) - (∫ u in (0 : ℝ)..1, G u)| ≤ (9 / 2) / W^2 := by
    rw [hFG]
    calc
      _ ≤ (2 * W * c + 2 * c) + 4 / W^2 :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add tailF tailG)) bulk)
      _ ≤ (1 / 2) / W^2 + 4 / W^2 := add_le_add_left ht _
      _ = _ := by rw [← add_div]; norm_num
  rw [hg, show (∫ u in a..1, F u) = W * ∫ u in a..1, w u / log (exp W * u) from
    intervalIntegral.integral_const_mul W _] at hfin
  convert hfin using 1
  congr 1
  ring

end Hyman
