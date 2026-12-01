namespace ScaleGammaSpectralDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit
open scoped BigOperators

/-- The causal truncated Gamma average of the actual ramp has a fixed finite
arithmetical prefix. Each term uses the same lower cutoff and Gamma density. -/
theorem gamma_ramp_finite_prefix {a u v₀ : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hv₀ : 0 ≤ v₀) :
    let N := ⌊Real.exp (u - v₀)⌋₊ + 1
    (∫ v in Ioi v₀, density a u v * U (Real.exp (u - v))) =
      (∑ n ∈ Finset.range N, ∫ v in Ioi v₀,
        density a u v * mangoldtRamp n (Real.exp (u - v))) +
      (∫ v in Ioi v₀,
        density a u v * ((1 + Real.eulerMascheroniConstant - (u - v)) *
          Real.exp (u - v))) := by
  dsimp only
  let N := ⌊Real.exp (u - v₀)⌋₊ + 1
  let μ := volume.restrict (Ioi v₀)
  let F (n : ℕ) (v : ℝ) := density a u v * mangoldtRamp n (Real.exp (u - v))
  let D (v : ℝ) := density a u v *
    ((1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v))
  have hDensity : Integrable (density a u) μ :=
    (density_integrable ha hu).mono_set (Ioi_subset_Ioi hv₀)
  have hDensityMeas : Measurable (density a u) := by
    unfold density
    fun_prop
  have hF (n : ℕ) : Integrable (F n) μ := by
    let M := mangoldtRamp n (Real.exp u)
    apply (hDensity.const_mul M).mono'
    · exact (hDensityMeas.mul ((mangoldtRamp_continuous n).comp
        (Real.continuous_exp.comp (continuous_const.sub continuous_id))).measurable).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hvpos : v ∈ Ioi (0 : ℝ) := hv₀.trans_lt (show v₀ < v from hv)
      have hd := density_nonnegative ha hu hvpos
      have hmono : mangoldtRamp n (Real.exp (u - v)) ≤ M := by
        unfold M mangoldtRamp
        gcongr
        exact sub_le_self u (show 0 < v from hvpos).le
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd (mangoldtRamp_nonneg _ _)),
        mul_comm M]
      exact mul_le_mul_of_nonneg_left hmono hd
  have hD : Integrable D μ := by
    let M := (|1 + Real.eulerMascheroniConstant - u| + 1) * Real.exp u
    apply (hDensity.const_mul M).mono'
    · have hcont : Continuous (fun v : ℝ =>
          (1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v)) := by
        fun_prop
      exact (hDensityMeas.mul hcont.measurable).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hvpos : v ∈ Ioi (0 : ℝ) := hv₀.trans_lt (show v₀ < v from hv)
      have hz : 0 ≤ v := (show 0 < v from hvpos).le
      have hExp : Real.exp (u - v) ≤ Real.exp u :=
        Real.exp_le_exp.mpr (sub_le_self _ hz)
      have hProd : v * Real.exp (u - v) ≤ Real.exp u := by
        have hve : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
        calc
          _ ≤ Real.exp v * Real.exp (u - v) :=
            mul_le_mul_of_nonneg_right hve (Real.exp_nonneg _)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have hInner :
          |(1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v)| ≤ M := by
        rw [show 1 + Real.eulerMascheroniConstant - (u - v) =
          (1 + Real.eulerMascheroniConstant - u) + v by ring,
          abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        have happ := abs_add_le (1 + Real.eulerMascheroniConstant - u) v
        rw [abs_of_nonneg hz] at happ
        calc
          _ ≤ (|1 + Real.eulerMascheroniConstant - u| + v) * Real.exp (u - v) :=
            mul_le_mul_of_nonneg_right happ (Real.exp_nonneg _)
          _ ≤ M := by
            dsimp only [M]
            rw [add_mul, add_mul, one_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hExp (abs_nonneg _)) hProd
      dsimp only [D]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonnegative ha hu hvpos), mul_comm M]
      exact mul_le_mul_of_nonneg_left hInner (density_nonnegative ha hu hvpos)
  change (∫ v, density a u v * U (Real.exp (u - v)) ∂μ) =
    (∑ n ∈ Finset.range N, ∫ v, F n v ∂μ) + ∫ v, D v ∂μ
  rw [← integral_finsetSum _ (fun n _ => hF n),
    ← integral_add (integrable_finsetSum _ (fun n _ => hF n)) hD]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hvle : v₀ ≤ v := (show v₀ < v from hv).le
  have hLt : Real.exp (u - v) < (N : ℝ) := by
    refine (Real.exp_le_exp.mpr (sub_le_sub_left hvle _)).trans_lt ?_
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one _
  change density a u v * U (Real.exp (u - v)) =
    (∑ n ∈ Finset.range N, F n v) + D v
  rw [U_eq_complete_ramps (Real.exp_nonneg _), Real.log_exp,
    mangoldtPart_eq_range (Real.exp_nonneg _) hLt]
  simp only [F, D, ← Finset.mul_sum]
  ring

end ScaleGammaSpectralDraft
