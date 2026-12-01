-- Insert in ExponentialMangoldtMellinDraft after importing the function-series API.

open Filter Asymptotics
open scoped Topology

private theorem norm_laplaceTerm_le {t a : ℝ} (ha : a ≤ t) (n : ℕ) :
    ‖laplaceTerm n t‖ ≤ (n : ℝ) * Real.exp (-a * n) := by
  have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_self (Nat.cast_nonneg n))
  simp only [laplaceTerm, coefficient, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_right hΛ (Real.exp_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg n)
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]

private theorem laplace_continuousOn : ContinuousOn laplace (Ioi 0) := by
  intro t ht
  have ht₀ : (0 : ℝ) < t := ht
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hmajor : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-a * n)) := by
    simpa only [pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 ha
  have hlim := tendstoUniformlyOn_tsum (f := laplaceTerm) (s := Ioi a) hmajor
    (fun n v hv => norm_laplaceTerm_le (le_of_lt hv) n)
  have hc : ContinuousOn laplace (Ioi a) := hlim.continuousOn
    (Filter.Eventually.of_forall (fun indices =>
      (continuous_finsetSum _ (fun n _ =>
        (show Continuous (laplaceTerm n) by unfold laplaceTerm; fun_prop))).continuousOn)).frequently
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds hat)).continuousWithinAt

private theorem laplace_exponential_bound :
    laplace =O[atTop] fun t : ℝ => Real.exp (-t) := by
  let C := ∑' n : ℕ, (n : ℝ) * Real.exp (-(n : ℝ))
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  have hmaj : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ))) := by
    simpa only [pow_one, neg_one_mul] using
      Real.summable_pow_mul_exp_neg_nat_mul 1 (show (0 : ℝ) < 1 by norm_num)
  apply Asymptotics.IsBigO.of_bound (Real.exp 1 * C)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hterm (n : ℕ) :
      ‖laplaceTerm n t‖ ≤ Real.exp (1 - t) * ((n : ℝ) * Real.exp (-(n : ℝ))) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [laplaceTerm, coefficient_zero]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hpow : -(n : ℝ) * t ≤ 1 - t + -(n : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr ht)]
    calc
      _ ≤ (n : ℝ) * Real.exp (-t * n) := norm_laplaceTerm_le le_rfl n
      _ ≤ (n : ℝ) * Real.exp (1 - t + -(n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact Real.exp_le_exp.mpr (by linarith only [hpow, show -t * n = -(n : ℝ) * t by ring])
      _ = _ := by rw [Real.exp_add]; ring
  change ‖∑' n, laplaceTerm n t‖ ≤ Real.exp 1 * C * ‖Real.exp (-t)‖
  calc
    _ ≤ Real.exp (1 - t) * C := tsum_of_norm_bounded
      (hmaj.hasSum.mul_left (Real.exp (1 - t))) hterm
    _ = _ := by rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_sub, Real.exp_neg]; ring

private def headDensity : ℝ → ℂ := (Ici (1 / 2 : ℝ)).indicator laplace

private theorem headDensity_locallyIntegrable : LocallyIntegrableOn headDensity (Ioi 0) := by
  have hloc : LocallyIntegrableOn laplace (Ioi 0) :=
    laplace_continuousOn.locallyIntegrableOn measurableSet_Ioi
  intro t ht
  obtain ⟨u, hu, hint⟩ := hloc t ht
  exact ⟨u, hu, hint.indicator measurableSet_Ici⟩

private theorem headDensity_exponential :
    headDensity =O[atTop] fun t : ℝ => Real.exp (-t) := by
  refine (Filter.EventuallyEq.isBigO ?_).trans laplace_exponential_bound
  filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with t ht
  exact indicator_of_mem ht _

private theorem headDensity_zero (b : ℝ) :
    headDensity =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-b) := by
  have hz : headDensity =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
    filter_upwards [(eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds] with t ht
    exact indicator_of_notMem ht.not_ge _
  exact hz.trans_isBigO (Asymptotics.isBigO_zero _ _)

/-- The part of the Mellin integral below argument two is entire in the
exponent, after inverting the integration variable. -/
theorem exponentialMangoldt_head_differentiable :
    Differentiable ℂ (mellin headDensity) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one headDensity_locallyIntegrable
    (by simpa only [neg_one_mul] using headDensity_exponential)
    (headDensity_zero (s.re - 1)) (by linarith)

theorem exponentialMangoldt_head_eq (s : ℂ) :
    mellin headDensity s =
      ∫ x : ℝ in Ioc 0 2, (x : ℂ) ^ (-s - 1) * (exponentialMangoldt x : ℂ) := by
  calc
    _ = mellin (fun t => headDensity t⁻¹) (-s) := by rw [mellin_comp_inv, neg_neg]
    _ = _ := by
      unfold mellin
      have hinter : Ioi (0 : ℝ) ∩ Ioc 0 2 = Ioc 0 2 :=
        Set.inter_eq_right.mpr Ioc_subset_Ioi_self
      rw [← hinter, ← setIntegral_indicator measurableSet_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx₀ : 0 < x := hx
      have hcut : (1 / 2 : ℝ) ≤ x⁻¹ ↔ x ≤ 2 := by
        rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hx₀]
      by_cases h : x ≤ 2
      · have hx2 : x ∈ Ioc (0 : ℝ) 2 := ⟨hx₀, h⟩
        have hxi : x⁻¹ ∈ Ici (1 / 2 : ℝ) := hcut.mpr h
        rw [indicator_of_mem hx2]
        simp only [headDensity, indicator_of_mem hxi, laplace_inv, smul_eq_mul]
      · have hx2 : x ∉ Ioc (0 : ℝ) 2 := fun hx' => h hx'.2
        have hxi : x⁻¹ ∉ Ici (1 / 2 : ℝ) := fun hx' => h (hcut.mp hx')
        rw [indicator_of_notMem hx2]
        simp only [headDensity, indicator_of_notMem hxi, smul_zero]

theorem exponentialMangoldt_head_analytic (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ =>
      ∫ x : ℝ in Ioc 0 2, (x : ℂ) ^ (-w - 1) * (exponentialMangoldt x : ℂ)) s := by
  have hEq := funext exponentialMangoldt_head_eq
  rw [← hEq]
  exact exponentialMangoldt_head_differentiable.analyticAt s
