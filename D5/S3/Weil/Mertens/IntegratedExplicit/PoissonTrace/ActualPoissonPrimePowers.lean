/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positive-width cosine trace has exact first-derivative jumps at prime powers. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth

/-! The width transfer cancels the nonsmooth terms of the full Mangoldt prefix locally.
Removing the locally finite causal responses leaves one smooth function on the positive half-line. -/

set_option autoImplicit false

noncomputable section

open Real Set Filter
open scoped ContDiff Topology
open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity (K)
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers

private def primePrefix (η : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, primeWeight n * clippedRamp η (log n) t

/-- The locally finite causal responses of all Mangoldt indices. -/
def primePowerResponse (η t : ℝ) : ℝ :=
  ∑' n : ℕ, primeWeight n * clippedRamp η (log n) t

private theorem part_eq_prefix (η t : ℝ) {N : ℕ} (hN : exp t < N) :
    primePowerResponse η t = primePrefix η N t := by
  apply tsum_eq_sum
  intro n hn
  have hNn : N ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
  have hlt : exp t < (n : ℝ) := hN.trans_le (by exact_mod_cast hNn)
  have ht : t ≤ log (n : ℝ) := (Real.le_log_iff_exp_le ((exp_pos t).trans hlt)).2 hlt.le
  simp [clippedRamp, max_eq_left (sub_nonpos.mpr ht)]

private theorem base_eq_prefix {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : exp t < N) :
    K t = arithmeticBackground t + primePrefix (1/2) N t := by
  have hsplit : exp (-t/2) * ∑ n ∈ Finset.range N, mangoldtRamp n (exp t) =
      primePrefix (1/2) N t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n = 0
    · subst n
      simp [mangoldtRamp, primeWeight]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [mangoldtRamp, max_comm (exp t / (n : ℝ) - 1), ← mul_left_comm,
        baselineRamp_formula hn', primeWeight]
      ring
  rw [K, abs_of_pos ht, U_eq_complete_ramps (exp_nonneg t),
    mangoldtPart_eq_range (exp_nonneg t) hN, log_exp, ← hsplit]
  unfold arithmeticBackground
  ring

private theorem local_background_smooth {η : ℝ} (hη : 0 < η) {N : ℕ}
    (hposN : (0 : ℝ) < N) :
    ContDiffOn ℝ ∞ (fun t => actualTrace η t - primePrefix η N t) (Ioo 0 (log N)) := by
  have hBase (t : ℝ) :
      HasSum (fun i : ℕ => baseWeight actualFrequency i * cos (actualFrequency i * t)) (K t) :=
    Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis t)
  have hη₂ : 0 < η^2 := by positivity
  let C := correction actualFrequency (η^2)
  let R (n : ℕ) (t : ℝ) := primeWeight n *
    (clippedRamp η (log n) t - clippedRamp (1/2) (log n) t)
  let S (t : ℝ) := ∑ n ∈ Finset.range N, R n t
  let B (t : ℝ) := arithmeticBackground t + C t - S t
  have hA₁ : ContDiffOn ℝ ∞ (deriv arithmeticBackground) (Ioi 0) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 arithmeticBackground_smooth |>.2
  have hA₂ : ContDiffOn ℝ ∞ (deriv (deriv arithmeticBackground)) (Ioi 0) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hA₁ |>.2
  have hF : ContDiffOn ℝ ∞ (fun t => deriv (deriv arithmeticBackground) t -
      arithmeticBackground t / 4) (Ioo 0 (log N)) :=
    (hA₂.sub (arithmeticBackground_smooth.div_const 4)).mono Ioo_subset_Ioi_self
  have hC : ContDiff ℝ 2 C :=
    correction_contDiff_two actualFrequency hη₂ (actualBase_summable hBase)
  have hR (n : ℕ) : ContDiff ℝ 2 (R n) :=
    contDiff_const.mul (rampCorrection_contDiff_two hη (log n))
  have hS : ContDiff ℝ 2 S := by
    have hs := ContDiff.sum (s := Finset.range N) (fun n _ => hR n)
    simpa only [S, Finset.sum_apply] using hs
  have hA : ContDiffOn ℝ 2 arithmeticBackground (Ioo 0 (log N)) :=
    (arithmeticBackground_smooth.of_le (by simp)).mono Ioo_subset_Ioi_self
  have hB : ContDiffOn ℝ 2 B (Ioo 0 (log N)) := (hA.add hC.contDiffOn).sub hS.contDiffOn
  have hs₁ (t : ℝ) : HasDerivAt S (∑ n ∈ Finset.range N, deriv (R n) t) t :=
    HasDerivAt.fun_sum (fun n _ => ((hR n).differentiable (by norm_num) t).hasDerivAt)
  have hs₁_eq : deriv S = fun t => ∑ n ∈ Finset.range N, deriv (R n) t := by
    funext t
    exact (hs₁ t).deriv
  have hr₁ (n : ℕ) : deriv (R n) = fun u => primeWeight n *
      deriv (fun v => clippedRamp η (log n) v - clippedRamp (1/2) (log n) v) u := by
    funext u
    exact (((rampCorrection_contDiff_two hη (log n)).differentiable
      (by norm_num) u).hasDerivAt.const_mul (primeWeight n)).deriv
  have hs₂ (t : ℝ) : HasDerivAt (deriv S)
      (η^2 * S t + (η^2 - 1/4) * primePrefix (1/2) N t) t := by
    rw [hs₁_eq]
    have hterm (n : ℕ) : HasDerivAt (deriv (R n))
        (η^2 * R n t + (η^2 - 1/4) *
          (primeWeight n * clippedRamp (1/2) (log n) t)) t := by
      rw [hr₁]
      convert (rampCorrection_resolvent hη (log n) t).const_mul (primeWeight n) using 1
      dsimp only [R]
      ring
    convert HasDerivAt.fun_sum (u := Finset.range N) (fun n _ => hterm n) using 1
    simp only [S, primePrefix, Finset.mul_sum, Finset.sum_add_distrib]
  have hODE : EqOn (deriv (deriv B)) (fun t => η^2 * B t +
      (deriv (deriv arithmeticBackground) t - arithmeticBackground t / 4)) (Ioo 0 (log N)) := by
    intro t ht
    have hAB (u : ℝ) (hu : 0 < u) :=
      ((arithmeticBackground_smooth.differentiableOn (by simp) u hu).differentiableAt
        (Ioi_mem_nhds hu)).hasDerivAt
    have hevent : deriv B =ᶠ[𝓝 t] (fun u => deriv arithmeticBackground u + deriv C u - deriv S u) := by
      filter_upwards [Ioi_mem_nhds ht.1] with u hu
      exact (((hAB u hu).add ((hC.differentiable (by norm_num) u).hasDerivAt)).sub
        ((hS.differentiable (by norm_num) u).hasDerivAt)).deriv
    have hAder := ((hA₁.differentiableOn (by simp) t ht.1).differentiableAt
      (Ioi_mem_nhds ht.1)).hasDerivAt
    have hCder := actualCorrection_resolvent hBase hη₂ t
    have hD := ((hAder.add hCder).sub (hs₂ t)).congr_of_eventuallyEq hevent
    have hN : exp t < (N : ℝ) := (exp_lt_exp.mpr ht.2).trans_eq (exp_log hposN)
    rw [hD.deriv, base_eq_prefix ht.1 hN]
    dsimp only [B, C]
    ring
  apply (smooth_of_resolvent isOpen_Ioo hB hF hODE).congr
  intro t ht
  have hN : exp t < (N : ℝ) := (exp_lt_exp.mpr ht.2).trans_eq (exp_log hposN)
  change actualTraceSquare (η^2) t - primePrefix η N t = B t
  rw [actualTrace_eq hBase hη₂ t, base_eq_prefix ht.1 hN]
  dsimp only [B, C, S, R, primePrefix]
  rw [show (∑ n ∈ Finset.range N, primeWeight n *
      (clippedRamp η (log n) t - clippedRamp (1/2) (log n) t)) =
      (∑ n ∈ Finset.range N, primeWeight n * clippedRamp η (log n) t) -
      (∑ n ∈ Finset.range N, primeWeight n * clippedRamp (1/2) (log n) t) by
        simp only [mul_sub, Finset.sum_sub_distrib]]
  ring

private theorem ramp_one_sided {η : ℝ} (hη : 0 < η) (ℓ : ℝ) :
    HasDerivWithinAt (clippedRamp η ℓ) 0 (Iic ℓ) ℓ ∧
      HasDerivWithinAt (clippedRamp η ℓ) 1 (Ici ℓ) ℓ := by
  constructor
  · apply (hasDerivAt_const ℓ (0 : ℝ)).hasDerivWithinAt.congr_of_mem
    · intro t ht
      simp [clippedRamp, max_eq_left (sub_nonpos.mpr (mem_Iic.mp ht))]
    · exact mem_Iic.mpr le_rfl
  · have hr : HasDerivAt (fun t : ℝ => sinh (η * (t - ℓ)) / η) 1 ℓ := by
      simpa [hη.ne'] using
        (((hasDerivAt_id ℓ).sub_const ℓ).const_mul η).sinh.div_const η
    apply hr.hasDerivWithinAt.congr_of_mem
    · intro t ht
      simp [clippedRamp, max_eq_right (sub_nonneg.mpr (mem_Ici.mp ht))]
    · exact mem_Ici.mpr le_rfl

private theorem weighted_ramp_differentiable {η t : ℝ} {n : ℕ}
    (h : log (n : ℝ) = t → ¬ IsPrimePow n) :
    DifferentiableAt ℝ (fun x => primeWeight n * clippedRamp η (log n) x) t := by
  rcases lt_trichotomy t (log (n : ℝ)) with hlt | heq | hgt
  · have hevent : (fun x => clippedRamp η (log n) x) =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [clippedRamp, max_eq_left (sub_nonpos.mpr (mem_Iio.mp hx).le)]
    exact (hevent.differentiableAt_iff.mpr (differentiableAt_const (c := (0 : ℝ)))).const_mul _
  · have hw : primeWeight n = 0 := by
      simp [primeWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (h heq.symm)]
    simpa only [hw, zero_mul] using
      (differentiableAt_const (𝕜 := ℝ) (x := t) (c := (0 : ℝ)))
  · have hevent : (fun x => clippedRamp η (log n) x) =ᶠ[𝓝 t]
        (fun x => sinh (η * (x - log n)) / η) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [clippedRamp, max_eq_right (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
    apply DifferentiableAt.const_mul
    exact hevent.differentiableAt_iff.mpr
      ((((differentiableAt_id.sub_const _).const_mul η).sinh).div_const η)

private theorem global_background_smooth {η : ℝ} (hη : 0 < η) :
    ContDiffOn ℝ ∞ (fun t => actualTrace η t - primePowerResponse η t) (Ioi 0) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨N, hN⟩ := exists_nat_gt (exp x)
  have hposN : (0 : ℝ) < N := (exp_pos x).trans hN
  have hxN : x < log (N : ℝ) := (Real.lt_log_iff_exp_lt hposN).2 hN
  refine ⟨Ioo 0 (log N), isOpen_Ioo, ⟨hx, hxN⟩, ?_⟩
  apply ((local_background_smooth hη hposN).mono inter_subset_right).congr
  intro t ht
  rw [part_eq_prefix η t ((exp_lt_exp.mpr ht.2.2).trans_eq (exp_log hposN))]

private theorem trace_locally_eq_background_add_prefix (η : ℝ) {t : ℝ} {N : ℕ}
    (hN : exp t < N) : actualTrace η =ᶠ[𝓝 t]
      (fun x => actualTrace η x - primePowerResponse η x + primePrefix η N x) := by
  filter_upwards [Real.continuous_exp.continuousAt.eventually_lt tendsto_const_nhds hN] with x hx
  rw [part_eq_prefix η x hx, sub_add_cancel]

private theorem background_differentiable {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    DifferentiableAt ℝ (fun x => actualTrace η x - primePowerResponse η x) t :=
  ((global_background_smooth hη).differentiableOn (by simp) t ht).differentiableAt
    (Ioi_mem_nhds ht)

private theorem trace_prime_power_hasDerivWithinAt {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : IsPrimePow n) : ∃ d : ℝ,
    HasDerivWithinAt (actualTrace η) d (Iic (log n)) (log n) ∧
      HasDerivWithinAt (actualTrace η) (d + primeWeight n) (Ici (log n)) (log n) := by
  have ht : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn.one_lt)
  have hposn : (0 : ℝ) < n := by exact_mod_cast hn.pos
  let N := n + 1
  have hN : exp (log (n : ℝ)) < (N : ℝ) := by
    rw [exp_log hposn]
    exact_mod_cast Nat.lt_succ_self n
  have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_succ_self n)
  let remainder : ℝ → ℝ := fun x => actualTrace η x - primePowerResponse η x +
    ∑ m ∈ (Finset.range N).erase n, primeWeight m * clippedRamp η (log m) x
  have hdiff : DifferentiableAt ℝ remainder (log n) := by
    apply (background_differentiable hη ht).add
    apply DifferentiableAt.fun_sum
    intro m hm
    apply weighted_ramp_differentiable
    intro heq hmprime
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hmprime.pos
    have hmn : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hmpos hposn heq
    exact (Finset.mem_erase.mp hm).1 (by exact_mod_cast hmn)
  have hevent : actualTrace η =ᶠ[𝓝 (log (n : ℝ))]
      (fun x => remainder x + primeWeight n * clippedRamp η (log n) x) := by
    filter_upwards [trace_locally_eq_background_add_prefix η hN] with x hx
    dsimp only [primePrefix] at hx
    unfold remainder
    rw [add_assoc, Finset.sum_erase_add _ _ hnN]
    exact hx
  obtain ⟨hleft, hright⟩ := ramp_one_sided hη (log n)
  refine ⟨deriv remainder (log n), ?_, ?_⟩
  · have h := hdiff.hasDerivAt.hasDerivWithinAt.add (hleft.const_mul (primeWeight n))
    simpa only [mul_zero, add_zero] using h.congr_of_eventuallyEq
      (hevent.filter_mono nhdsWithin_le_nhds) (hevent.eq_of_nhds)
  · have h := hdiff.hasDerivAt.hasDerivWithinAt.add (hright.const_mul (primeWeight n))
    simpa only [mul_one] using h.congr_of_eventuallyEq
      (hevent.filter_mono nhdsWithin_le_nhds) (hevent.eq_of_nhds)

private theorem trace_prime_power_derivative_jump {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : IsPrimePow n) :
    DifferentiableWithinAt ℝ (actualTrace η) (Iic (log n)) (log n) ∧
      DifferentiableWithinAt ℝ (actualTrace η) (Ici (log n)) (log n) ∧
      derivWithin (actualTrace η) (Ici (log n)) (log n) -
        derivWithin (actualTrace η) (Iic (log n)) (log n) = primeWeight n := by
  obtain ⟨d, hleft, hright⟩ := trace_prime_power_hasDerivWithinAt hη hn
  refine ⟨hleft.differentiableWithinAt, hright.differentiableWithinAt, ?_⟩
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iic _),
    hright.derivWithin (uniqueDiffWithinAt_Ici _), add_sub_cancel_left]

private theorem trace_differentiable_iff {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    DifferentiableAt ℝ (actualTrace η) t ↔ ∀ n : ℕ, IsPrimePow n → t ≠ log n := by
  constructor
  · intro h n hn heq
    subst t
    obtain ⟨_, _, hjump⟩ := trace_prime_power_derivative_jump hη hn
    rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
      h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _), sub_self] at hjump
    have hw : 0 < primeWeight n := by
      apply div_pos (ArithmeticFunction.vonMangoldt_pos_iff.mpr hn)
      exact Real.sqrt_pos.2 (by exact_mod_cast hn.pos)
    exact hw.ne' hjump.symm
  · intro h
    obtain ⟨N, hN⟩ := exists_nat_gt (exp t)
    apply (trace_locally_eq_background_add_prefix η hN).differentiableAt_iff.mpr
    apply (background_differentiable hη ht).add
    unfold primePrefix
    apply DifferentiableAt.fun_sum
    intro n _
    exact weighted_ramp_differentiable (fun heq hn => h n hn heq.symm)

/-- At every positive width the full causal response accounts for every corner of the trace
on the positive half-line, with the von Mangoldt weight as the exact derivative jump. -/
theorem classify {η : ℝ} (hη : 0 < η) :
    ContDiffOn ℝ ∞ (fun t => actualTrace η t - primePowerResponse η t) (Ioi 0) ∧
      (∀ {t : ℝ}, 0 < t →
        (DifferentiableAt ℝ (actualTrace η) t ↔ ∀ n : ℕ, IsPrimePow n → t ≠ log n)) ∧
      (∀ {n : ℕ}, IsPrimePow n →
        DifferentiableWithinAt ℝ (actualTrace η) (Iic (log n)) (log n) ∧
        DifferentiableWithinAt ℝ (actualTrace η) (Ici (log n)) (log n) ∧
        derivWithin (actualTrace η) (Ici (log n)) (log n) -
          derivWithin (actualTrace η) (Iic (log n)) (log n) =
            ArithmeticFunction.vonMangoldt n / sqrt n) :=
  ⟨global_background_smooth hη, fun ht => trace_differentiable_iff hη ht,
    fun hn => trace_prime_power_derivative_jump hη hn⟩

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
