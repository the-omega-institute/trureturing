import D5.S3.Arith.Robin.PriceRecord.IntegerInfimumSecondOrder
import D5.S3.Arith.Robin.Analytic.LogLogGlobalCurvature
import FixedPriceMinimizerClock
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection

open Filter Finset Real
open scoped BigOperators Topology
open FixedSupportIntegerActivationEnvelope
  (supportedAdmissible integerValues integerInfimum clockIncrement eulerTerm tailCost linearCost)
open FixedLayerFiniteActivation (fixedPriceMinimum)
open FixedPriceMinimizerClock (IsMinimizer fixed_price_minimizer_clock_tendsto)
open RealInfimumPrimeBoundary (prefixH prefixPrice prefixH_atTop)
open OwnClockFixedSupport
  (primeSupport theta terminalCost clock phi baseline tangentRemainder tangent_remainder_nonnegative)
open BoundaryPrimePrice (benefit probability benefit_log probability_mem)
open D5.S3.Arith.Robin.ActualRobinClockCovariance (g)
open D5.S3.Arith.Robin.Analytic.LogLogGlobalCurvature (loglog_tangent_gap_quadratic)

private def integerCost (S : Finset ℕ) (a : ℕ → ℕ) : ℝ :=
  phi S (fun p => (a p : ℝ)) - baseline S

private def IsIntegerMinimizer (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  supportedAdmissible S a ∧
    ∀ b : ℕ → ℕ, supportedAdmissible S b → integerCost S a ≤ integerCost S b

private lemma clock_term_nonnegative {S : Finset ℕ} (hS : primeSupport S)
    {a : ℕ → ℕ} (ha : supportedAdmissible S a) {p : ℕ} (hp : p ∈ S) :
    0 ≤ ((a p : ℝ) - 1) * log (p : ℝ) := by
  have haR : (1 : ℝ) ≤ a p := by exact_mod_cast ha p hp
  exact mul_nonneg (sub_nonneg.mpr haR) (hS p hp).log_pos.le

private lemma clock_nonnegative {S : Finset ℕ} (hS : primeSupport S)
    {a : ℕ → ℕ} (ha : supportedAdmissible S a) : 0 ≤ clockIncrement S a := by
  unfold clockIncrement
  exact sum_nonneg (fun _ hp => clock_term_nonnegative hS ha hp)

private lemma clock_eq (S : Finset ℕ) (a : ℕ → ℕ) :
    clock S (fun p => (a p : ℝ)) = theta S + clockIncrement S a := by
  unfold clock theta clockIncrement
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

private lemma probability_eq (p k : ℕ) :
    probability (p : ℝ) (k : ℝ) = 1 / (p : ℝ) ^ (k + 1) := by
  unfold probability
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp,
    rpow_neg (Nat.cast_nonneg p), rpow_natCast, one_div]

private lemma tail_nonnegative {S : Finset ℕ} (hS : primeSupport S)
    {a : ℕ → ℕ} (ha : supportedAdmissible S a) : 0 ≤ tailCost S a := by
  unfold tailCost
  apply sum_nonneg
  intro p hp
  have hpR : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  have haR : (1 : ℝ) ≤ a p := by exact_mod_cast ha p hp
  obtain ⟨hpos, hlt⟩ := probability_mem hpR haR
  rw [probability_eq] at hpos hlt
  unfold eulerTerm
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hlt.le) (sub_le_self _ hpos.le))

private lemma integer_cost_eq {S : Finset ℕ} (hS : primeSupport S)
    {a : ℕ → ℕ} (ha : supportedAdmissible S a) :
    integerCost S a =
      terminalCost (theta S + clockIncrement S a) - terminalCost (theta S) + tailCost S a := by
  have hbenefit : (∑ p ∈ S, benefit (p : ℝ) (a p : ℝ)) =
      -tailCost S a - ∑ p ∈ S, log (1 - (p : ℝ) ^ (-1 : ℝ)) := by
    calc
      _ = ∑ p ∈ S, (-eulerTerm p (a p) - log (1 - (p : ℝ) ^ (-1 : ℝ))) := by
        apply sum_congr rfl
        intro p hp
        have hpR : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
        have haR : (1 : ℝ) ≤ a p := by exact_mod_cast ha p hp
        rw [benefit_log hpR haR, probability_eq, eulerTerm, neg_neg]
      _ = _ := by rw [sum_sub_distrib, sum_neg_distrib]; rfl
  unfold integerCost phi baseline
  rw [clock_eq, hbenefit]
  ring

private lemma linear_cost_eq (S : Finset ℕ) (lam : ℝ) (a : ℕ → ℕ) :
    linearCost S lam a = lam * clockIncrement S a + tailCost S a := by
  simp only [linearCost, clockIncrement, tailCost, mul_sum, sum_add_distrib, mul_assoc]

private lemma log_bound_of_terminal_sublevel {H T c : ℝ}
    (hH : 1 < H) (hT : 1 < T) (hc : terminalCost T - terminalCost H ≤ c) :
    log T ≤ log H * exp c := by
  have hh : log (log T) ≤ log (log H) + c := by
    simpa only [terminalCost] using (sub_le_iff_le_add'.mp hc)
  have hex := exp_le_exp.mpr hh
  simpa only [exp_add, exp_log (log_pos hT), exp_log (log_pos hH)] using hex

/-- A clock-bounded sublevel has representatives in the finite product of
natural exponent intervals. Each representative equals one off support. -/
private theorem exists_supported_minimizer {S : Finset ℕ} (hS : primeSupport S)
    (f : (ℕ → ℕ) → ℝ)
    (hcongr : ∀ a b : ℕ → ℕ, (∀ p ∈ S, a p = b p) → f a = f b)
    {B : ℝ}
    (hsub : ∀ a : ℕ → ℕ, supportedAdmissible S a →
      f a ≤ f (fun _ => 1) → clockIncrement S a ≤ B) :
    ∃ a : ℕ → ℕ, supportedAdmissible S a ∧
      ∀ b : ℕ → ℕ, supportedAdmissible S b → f a ≤ f b := by
  classical
  let K : ℕ → ℕ := fun p => Nat.ceil (B / log (p : ℝ))
  let extend : (∀ p : S, Fin (K p.val + 1)) → ℕ → ℕ :=
    fun v p => if hp : p ∈ S then (v ⟨p, hp⟩).val + 1 else 1
  let zero : ∀ p : S, Fin (K p.val + 1) := fun p => ⟨0, Nat.zero_lt_succ _⟩
  obtain ⟨v, _, hv⟩ := (Finset.univ : Finset (∀ p : S, Fin (K p.val + 1))).exists_min_image
    (fun w => f (extend w)) ⟨zero, mem_univ _⟩
  refine ⟨extend v, ?_, ?_⟩
  · intro p hp
    simpa only [extend, dif_pos hp] using Nat.succ_le_succ (Nat.zero_le (v ⟨p, hp⟩).val)
  · intro b hb
    by_cases hbsub : f b ≤ f (fun _ => 1)
    · have hcap (p : S) : b p.val - 1 < K p.val + 1 := by
        have hterm : ((b p.val : ℝ) - 1) * log (p.val : ℝ) ≤ clockIncrement S b := by
          unfold clockIncrement
          exact single_le_sum (fun _ hq => clock_term_nonnegative hS hb hq) p.property
        have hlog := (hS p.val p.property).log_pos
        have hR : (b p.val : ℝ) - 1 ≤ (K p.val : ℝ) :=
          ((le_div_iff₀ hlog).2 (hterm.trans (hsub b hb hbsub))).trans (Nat.le_ceil _)
        have hN : b p.val - 1 ≤ K p.val := by
          have hcast : ((b p.val - 1 : ℕ) : ℝ) ≤ (K p.val : ℝ) := by
            rw [Nat.cast_sub (hb p.val p.property), Nat.cast_one]
            exact hR
          exact_mod_cast hcast
        exact Nat.lt_succ_of_le hN
      let w : ∀ p : S, Fin (K p.val + 1) := fun p => ⟨b p.val - 1, hcap p⟩
      have hrep : f (extend w) = f b := by
        apply hcongr
        intro p hp
        simpa only [extend, dif_pos hp, w] using Nat.sub_add_cancel (hb p hp)
      exact (hv w (mem_univ w)).trans_eq hrep
    · have hrep : f (extend zero) = f (fun _ => 1) := by
        apply hcongr
        intro p hp
        simp [extend, hp, zero]
      exact ((hv zero (mem_univ zero)).trans_eq hrep).trans (le_of_lt (lt_of_not_ge hbsub))

private theorem fixed_price_attained {S : Finset ℕ} (hS : primeSupport S)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ a : ℕ → ℕ, IsMinimizer S lam a ∧ linearCost S lam a = fixedPriceMinimum S lam := by
  have hcongr (a b : ℕ → ℕ) (hab : ∀ p ∈ S, a p = b p) :
      linearCost S lam a = linearCost S lam b := by
    unfold linearCost
    exact sum_congr rfl (fun p hp => by rw [hab p hp])
  have hsub (a : ℕ → ℕ) (ha : supportedAdmissible S a)
      (h : linearCost S lam a ≤ linearCost S lam (fun _ => 1)) :
      clockIncrement S a ≤ linearCost S lam (fun _ => 1) / lam := by
    apply (le_div_iff₀ hlam).2
    calc
      clockIncrement S a * lam = lam * clockIncrement S a := mul_comm _ _
      _ ≤ linearCost S lam a := by
        rw [linear_cost_eq]
        exact le_add_of_nonneg_right (tail_nonnegative hS ha)
      _ ≤ linearCost S lam (fun _ => 1) := h
  obtain ⟨a, ha, hmin⟩ := exists_supported_minimizer hS (linearCost S lam) hcongr hsub
  have hleast : IsLeast {v : ℝ | ∃ b : ℕ → ℕ,
      supportedAdmissible S b ∧ linearCost S lam b = v} (linearCost S lam a) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hmin b hb
  exact ⟨a, ⟨ha, hmin⟩, hleast.csInf_eq.symm⟩

private theorem integer_infimum_attained {S : Finset ℕ} (hS : primeSupport S)
    (hH : 1 < theta S) :
    ∃ a : ℕ → ℕ, IsIntegerMinimizer S a ∧ integerCost S a = integerInfimum S := by
  have hcongr (a b : ℕ → ℕ) (hab : ∀ p ∈ S, a p = b p) :
      integerCost S a = integerCost S b := by
    have hclock : clock S (fun p => (a p : ℝ)) = clock S (fun p => (b p : ℝ)) := by
      unfold clock
      exact sum_congr rfl (fun p hp => by rw [hab p hp])
    have hbenefit : (∑ p ∈ S, benefit (p : ℝ) (a p : ℝ)) =
        ∑ p ∈ S, benefit (p : ℝ) (b p : ℝ) :=
      sum_congr rfl (fun p hp => by rw [hab p hp])
    unfold integerCost phi
    rw [hclock, hbenefit]
  have hsub (a : ℕ → ℕ) (ha : supportedAdmissible S a)
      (h : integerCost S a ≤ integerCost S (fun _ => 1)) :
      clockIncrement S a ≤ exp (log (theta S) * exp (integerCost S (fun _ => 1))) - theta S := by
    have hT : 1 < theta S + clockIncrement S a :=
      hH.trans_le (le_add_of_nonneg_right (clock_nonnegative hS ha))
    have hcost : terminalCost (theta S + clockIncrement S a) - terminalCost (theta S) ≤
        integerCost S (fun _ => 1) := by
      rw [integer_cost_eq hS ha] at h
      linarith only [h, tail_nonnegative hS ha]
    have hex := exp_le_exp.mpr (log_bound_of_terminal_sublevel hH hT hcost)
    rw [exp_log (zero_lt_one.trans hT)] at hex
    linarith only [hex]
  obtain ⟨a, ha, hmin⟩ := exists_supported_minimizer hS (integerCost S) hcongr hsub
  have hleast : IsLeast (integerValues S) (integerCost S a) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hmin b hb
  exact ⟨a, ⟨ha, hmin⟩, hleast.csInf_eq.symm⟩

/-- Take the supporting price at the clock of the nonlinear minimizer.
For the general concave-coordinate rule, see Oleg R. Musin,
*Higher-order colossally abundant numbers*, arXiv:2609.33794v2, Theorem 2.2.
The primewise rule used by the clock theorem goes back to Alaoglu and Erdős,
*On highly composite and similar numbers* (1944), §3, Theorem 10.
Musin's §2.1 includes the treatment of ties. -/
private theorem own_price_minimizer {S : Finset ℕ} (hS : primeSupport S)
    (hH : 1 < theta S) {a : ℕ → ℕ} (ha : IsIntegerMinimizer S a) :
    IsMinimizer S (g (theta S + clockIncrement S a)) a := by
  refine ⟨ha.1, ?_⟩
  intro b hb
  have hTa := hH.trans_le (le_add_of_nonneg_right (clock_nonnegative hS ha.1))
  have hTb := hH.trans_le (le_add_of_nonneg_right (clock_nonnegative hS hb))
  have hrem := (tangent_remainder_nonnegative hTa hTb).1
  have hmin := ha.2 b hb
  rw [integer_cost_eq hS ha.1, integer_cost_eq hS hb] at hmin
  unfold tangentRemainder at hrem
  rw [linear_cost_eq, linear_cost_eq]
  nlinarith only [hrem, hmin]

private lemma fixed_price_cost_eq {S : Finset ℕ} (hS : primeSupport S)
    {a : ℕ → ℕ} (ha : supportedAdmissible S a) :
    linearCost S (g (theta S)) a =
      integerCost S a + tangentRemainder (theta S) (theta S + clockIncrement S a) := by
  rw [linear_cost_eq, integer_cost_eq hS ha, tangentRemainder]
  ring

private theorem minimum_gap_bounds {S : Finset ℕ} (hS : primeSupport S) {a b : ℕ → ℕ}
    (ha : IsMinimizer S (g (theta S)) a)
    (hVa : linearCost S (g (theta S)) a = fixedPriceMinimum S (g (theta S)))
    (hb : IsIntegerMinimizer S b) (hIb : integerCost S b = integerInfimum S) :
    tangentRemainder (theta S) (theta S + clockIncrement S a) ≤
        fixedPriceMinimum S (g (theta S)) - integerInfimum S ∧
      fixedPriceMinimum S (g (theta S)) - integerInfimum S ≤
        tangentRemainder (theta S) (theta S + clockIncrement S b) := by
  have hfa := fixed_price_cost_eq hS ha.1
  have hfb := fixed_price_cost_eq hS hb.1
  have hlinear := ha.2 b hb.1
  have hinteger := hb.2 a ha.1
  constructor <;> linarith only [hfa, hfb, hlinear, hinteger, hVa, hIb]

private theorem log_prefix_atTop : Tendsto (fun P => log (prefixH P)) atTop atTop :=
  tendsto_log_atTop.comp prefixH_atTop

private theorem sqrt_prefix_atTop : Tendsto (fun P => sqrt (prefixH P)) atTop atTop :=
  tendsto_sqrt_atTop.comp prefixH_atTop

private theorem log_mul_infimum_tendsto_zero :
    Tendsto (fun P => log (prefixH P) * integerInfimum (Nat.primesLE P)) atTop (𝓝 0) := by
  have h := IntegerInfimumSecondOrder.actual_integer_infimum_second_order.div_atTop log_prefix_atTop
  have hcentered : Tendsto (fun P => sqrt (prefixH P) * log (prefixH P) *
      integerInfimum (Nat.primesLE P) - 2 * sqrt 2) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [log_prefix_atTop.eventually_gt_atTop 0] with P hL
    exact mul_div_cancel_left₀ _ hL.ne'
  have hlead := hcentered.add_const (2 * sqrt 2)
  simp only [sub_add_cancel, zero_add] at hlead
  apply (hlead.div_atTop sqrt_prefix_atTop).congr'
  filter_upwards [prefixH_atTop.eventually_gt_atTop 0] with P hH
  rw [mul_assoc, mul_div_cancel_left₀ _ (sqrt_pos.mpr hH).ne']

private theorem relative_log_tendsto {T : ℕ → ℝ}
    (hT : ∀ᶠ P in atTop, 1 < T P)
    (hrel : Tendsto (fun P => T P / prefixH P) atTop (𝓝 1)) :
    Tendsto (fun P => log (T P) / log (prefixH P)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun P => log (T P / prefixH P)) atTop (𝓝 0) := by
    simpa only [log_one] using hrel.log one_ne_zero
  have h := (hlog.div_atTop log_prefix_atTop).const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [prefixH_atTop.eventually_gt_atTop 1, hT] with P hH hTP
  change 1 + log (T P / prefixH P) / log (prefixH P) = log (T P) / log (prefixH P)
  rw [log_div (zero_lt_one.trans hTP).ne' (zero_lt_one.trans hH).ne']
  field_simp [(log_pos hH).ne'] <;> ring

private def prefixClock (P : ℕ) (a : ℕ → ℕ) : ℝ :=
  prefixH P + clockIncrement (Nat.primesLE P) a

private lemma prefix_support (P : ℕ) : primeSupport (Nat.primesLE P) :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2

private lemma prefix_price_pos {P : ℕ} (hH : 1 < prefixH P) : 0 < prefixPrice P :=
  one_div_pos.mpr (mul_pos (zero_lt_one.trans hH) (log_pos hH))

private theorem own_price_ratio {a : ℕ → ℕ → ℕ}
    (ha : ∀ᶠ P in atTop, supportedAdmissible (Nat.primesLE P) (a P) ∧
      integerCost (Nat.primesLE P) (a P) = integerInfimum (Nat.primesLE P)) :
    Tendsto (fun P => g (prefixClock P (a P)) / prefixPrice P) atTop (𝓝 1) := by
  let T : ℕ → ℝ := fun P => prefixClock P (a P)
  have hI : Tendsto (fun P => integerInfimum (Nat.primesLE P)) atTop (𝓝 0) := by
    apply (log_mul_infimum_tendsto_zero.div_atTop log_prefix_atTop).congr'
    filter_upwards [log_prefix_atTop.eventually_gt_atTop 0] with P hL
    exact mul_div_cancel_left₀ _ hL.ne'
  have hHT : ∀ᶠ P in atTop, prefixH P ≤ T P := ha.mono fun P h =>
    le_add_of_nonneg_right (clock_nonnegative (prefix_support P) h.1)
  have hT : ∀ᶠ P in atTop, 1 < T P := by
    filter_upwards [prefixH_atTop.eventually_gt_atTop 1, hHT] with P hH hle
    exact hH.trans_le hle
  have hbound : ∀ᶠ P in atTop, 0 ≤ log (T P / prefixH P) ∧
      log (T P / prefixH P) ≤ 2 * (log (prefixH P) * integerInfimum (Nat.primesLE P)) := by
    filter_upwards [ha, hHT, prefixH_atTop.eventually_gt_atTop 1,
      hI.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with P hAP hle hH hIlt
    have hTP := hH.trans_le hle
    have hH0 := zero_lt_one.trans hH
    have hL := log_pos hH
    have hterm : terminalCost (T P) - terminalCost (prefixH P) ≤
        integerInfimum (Nat.primesLE P) := by
      have hcost := integer_cost_eq (prefix_support P) hAP.1
      rw [hAP.2] at hcost
      change integerInfimum (Nat.primesLE P) =
        terminalCost (T P) - terminalCost (prefixH P) + tailCost (Nat.primesLE P) (a P) at hcost
      linarith only [hcost, tail_nonnegative (prefix_support P) hAP.1]
    have hterm0 : 0 ≤ terminalCost (T P) - terminalCost (prefixH P) :=
      sub_nonneg.mpr (log_le_log hL (log_le_log hH0 hle))
    have hI0 := hterm0.trans hterm
    have hexp : exp (integerInfimum (Nat.primesLE P)) - 1 ≤
        2 * integerInfimum (Nat.primesLE P) := by
      have habs := abs_exp_sub_one_le (show |integerInfimum (Nat.primesLE P)| ≤ 1 by
        simpa only [abs_of_nonneg hI0] using hIlt.le)
      rw [abs_of_nonneg hI0] at habs
      exact (le_abs_self _).trans habs
    have hlog := log_bound_of_terminal_sublevel hH hTP hterm
    refine ⟨log_nonneg ((le_div_iff₀ hH0).2 (by simpa only [one_mul] using hle)), ?_⟩
    rw [log_div (zero_lt_one.trans hTP).ne' hH0.ne']
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hexp hL.le]
  have hupper := log_mul_infimum_tendsto_zero.const_mul 2
  rw [mul_zero] at hupper
  have hlog : Tendsto (fun P => log (T P / prefixH P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  have hrel : Tendsto (fun P => T P / prefixH P) atTop (𝓝 1) := by
    have hex := continuous_exp.continuousAt.tendsto.comp hlog
    rw [exp_zero] at hex
    apply hex.congr'
    filter_upwards [hHT, prefixH_atTop.eventually_gt_atTop 1] with P hle hH
    exact exp_log (div_pos (zero_lt_one.trans (hH.trans_le hle)) (zero_lt_one.trans hH))
  have h := (hrel.mul (relative_log_tendsto hT hrel)).inv₀ (by norm_num : (1 * 1 : ℝ) ≠ 0)
  simp only [mul_one, inv_one] at h
  apply h.congr'
  filter_upwards [prefixH_atTop.eventually_gt_atTop 1, hT] with P hH hTP
  change ((T P / prefixH P) * (log (T P) / log (prefixH P)))⁻¹ =
    g (T P) / prefixPrice P
  unfold prefixPrice g
  field_simp [(zero_lt_one.trans hH).ne', (log_pos hH).ne',
    (zero_lt_one.trans hTP).ne', (log_pos hTP).ne'] <;> ring

private def tangentQuadratic (T u : ℝ) : ℝ :=
  (1 + log T) / (T ^ 2 * log T ^ 2) * u ^ 2 / 2

private theorem scaled_quadratic_tendsto {T u : ℕ → ℝ}
    (hHT : ∀ᶠ P in atTop, prefixH P ≤ T P)
    (hrel : Tendsto (fun P => T P / prefixH P) atTop (𝓝 1))
    (hu : Tendsto (fun P => u P / sqrt (prefixH P)) atTop (𝓝 (sqrt 2))) :
    Tendsto (fun P => prefixH P * log (prefixH P) * tangentQuadratic (T P) (u P))
      atTop (𝓝 1) := by
  have hT : ∀ᶠ P in atTop, 1 < T P := by
    filter_upwards [prefixH_atTop.eventually_gt_atTop 1, hHT] with P hH hle
    exact hH.trans_le hle
  have htop : Tendsto (fun P => log (T P)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono' atTop hHT prefixH_atTop)
  have hu₂ := (hu.pow 2).div_const 2
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self (by norm_num : (2 : ℝ) ≠ 0)] at hu₂
  have hden := (hrel.pow 2).mul (relative_log_tendsto hT hrel)
  simp only [one_pow, one_mul] at hden
  have hlog := (htop.const_div_atTop (1 : ℝ)).const_add 1
  rw [add_zero] at hlog
  have h := (hu₂.div hden one_ne_zero).mul hlog
  simp only [div_one, one_mul] at h
  apply h.congr'
  filter_upwards [prefixH_atTop.eventually_gt_atTop 1, hT] with P hH hTP
  have hH0 := zero_lt_one.trans hH
  change (u P / sqrt (prefixH P)) ^ 2 / 2 /
      ((T P / prefixH P) ^ 2 * (log (T P) / log (prefixH P))) * (1 + 1 / log (T P)) =
    prefixH P * log (prefixH P) * tangentQuadratic (T P) (u P)
  rw [div_pow, sq_sqrt hH0.le]
  unfold tangentQuadratic
  field_simp [hH0.ne', (log_pos hH).ne', (zero_lt_one.trans hTP).ne', (log_pos hTP).ne']
  <;> ring

private theorem scaled_remainder_tendsto {u : ℕ → ℝ}
    (hu₀ : ∀ᶠ P in atTop, 0 ≤ u P)
    (hu : Tendsto (fun P => u P / sqrt (prefixH P)) atTop (𝓝 (sqrt 2))) :
    Tendsto (fun P => prefixH P * log (prefixH P) *
      tangentRemainder (prefixH P) (prefixH P + u P)) atTop (𝓝 1) := by
  have hHT : ∀ᶠ P in atTop, prefixH P ≤ prefixH P + u P :=
    hu₀.mono fun _ h => le_add_of_nonneg_right h
  have hrel : Tendsto (fun P => (prefixH P + u P) / prefixH P) atTop (𝓝 1) := by
    have h := (hu.div_atTop sqrt_prefix_atTop).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [prefixH_atTop.eventually_gt_atTop 0] with P hH
    change 1 + u P / sqrt (prefixH P) / sqrt (prefixH P) = (prefixH P + u P) / prefixH P
    rw [div_div, ← pow_two, sq_sqrt hH.le, add_div, div_self hH.ne']
  have hbase : Tendsto (fun P => prefixH P / prefixH P) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [prefixH_atTop.eventually_gt_atTop 0] with P hH
    exact (div_self hH.ne').symm
  have hbounds : ∀ᶠ P in atTop,
      let H := prefixH P
      let T := H + u P
      H * log H * tangentQuadratic T (u P) ≤ H * log H * tangentRemainder H T ∧
      H * log H * tangentRemainder H T ≤ H * log H * tangentQuadratic H (u P) := by
    filter_upwards [prefixH_atTop.eventually_gt_atTop 1, hHT] with P hH hle
    let H := prefixH P
    let T := H + u P
    have hHT' : H ≤ T := hle
    have hT : 1 < T := hH.trans_le hHT'
    have hdiff : T - H = u P := by dsimp only [T]; ring
    have hq := loglog_tangent_gap_quadratic (a := H) hH hT
    dsimp only at hq
    rw [max_eq_right hHT', min_eq_left hHT'] at hq
    have hq' : tangentQuadratic T (u P) ≤ tangentRemainder H T ∧
        tangentRemainder H T ≤ tangentQuadratic H (u P) := by
      have hrem : tangentRemainder H T =
          log (log H) + (T - H) / (H * log H) - log (log T) := by
        simp only [tangentRemainder, terminalCost, g, one_div, div_eq_mul_inv]
        ring
      rw [hrem]
      simpa only [tangentQuadratic, hdiff] using hq
    have hpos : 0 ≤ H * log H := mul_nonneg (zero_lt_one.trans hH).le (log_pos hH).le
    exact ⟨mul_le_mul_of_nonneg_left hq'.1 hpos, mul_le_mul_of_nonneg_left hq'.2 hpos⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scaled_quadratic_tendsto hHT hrel hu)
    (scaled_quadratic_tendsto (Eventually.of_forall fun _ => le_rfl) hbase hu)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- On the literal prime prefix, the fixed-price minimum minus the nonlinear
integer infimum is asymptotic to `1 / (H * log H)`. -/
theorem fixed_price_tangent_correction_tendsto :
    Tendsto (fun P : ℕ =>
      prefixH P * log (prefixH P) *
        (fixedPriceMinimum (Nat.primesLE P) (prefixPrice P) -
          integerInfimum (Nat.primesLE P))) atTop (𝓝 1) := by
  classical
  have hex (P : ℕ) : ∃ a b : ℕ → ℕ, 1 < prefixH P →
      (IsMinimizer (Nat.primesLE P) (prefixPrice P) a ∧
        linearCost (Nat.primesLE P) (prefixPrice P) a =
          fixedPriceMinimum (Nat.primesLE P) (prefixPrice P)) ∧
      (IsIntegerMinimizer (Nat.primesLE P) b ∧
        integerCost (Nat.primesLE P) b = integerInfimum (Nat.primesLE P)) := by
    by_cases hH : 1 < prefixH P
    · obtain ⟨a, ha⟩ := fixed_price_attained (prefix_support P) (prefix_price_pos hH)
      obtain ⟨b, hb⟩ := integer_infimum_attained (prefix_support P) hH
      exact ⟨a, b, fun _ => ⟨ha, hb⟩⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h => (hH h).elim⟩
  choose a b hab using hex
  have hH := prefixH_atTop.eventually_gt_atTop 1
  have ha : ∀ᶠ P in atTop, IsMinimizer (Nat.primesLE P) (prefixPrice P) (a P) :=
    hH.mono fun P h => (hab P h).1.1
  have hb : ∀ᶠ P in atTop, IsIntegerMinimizer (Nat.primesLE P) (b P) :=
    hH.mono fun P h => (hab P h).2.1
  have hrel₀ : Tendsto (fun P => prefixPrice P / prefixPrice P) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [hH] with P h
    exact (div_self (prefix_price_pos h).ne').symm
  have hrel₁ := own_price_ratio (a := b) (hH.mono fun P h =>
    ⟨(hab P h).2.1.1, (hab P h).2.2⟩)
  have hown : ∀ᶠ P in atTop, IsMinimizer (Nat.primesLE P) (g (prefixClock P (b P))) (b P) :=
    hH.mono fun P h => own_price_minimizer (prefix_support P) h (hab P h).2.1
  have haClock := fixed_price_minimizer_clock_tendsto hrel₀ ha
  have hbClock := fixed_price_minimizer_clock_tendsto hrel₁ hown
  have ha₀ : ∀ᶠ P in atTop, 0 ≤ clockIncrement (Nat.primesLE P) (a P) :=
    ha.mono fun P h => clock_nonnegative (prefix_support P) h.1
  have hb₀ : ∀ᶠ P in atTop, 0 ≤ clockIncrement (Nat.primesLE P) (b P) :=
    hb.mono fun P h => clock_nonnegative (prefix_support P) h.1
  have hbounds : ∀ᶠ P in atTop,
      let H := prefixH P
      let V := fixedPriceMinimum (Nat.primesLE P) (prefixPrice P)
      let I := integerInfimum (Nat.primesLE P)
      H * log H * tangentRemainder H (prefixClock P (a P)) ≤ H * log H * (V - I) ∧
      H * log H * (V - I) ≤ H * log H * tangentRemainder H (prefixClock P (b P)) := by
    filter_upwards [hH] with P h
    have hs : 0 ≤ prefixH P * log (prefixH P) :=
      mul_nonneg (zero_lt_one.trans h).le (log_pos h).le
    obtain ⟨⟨haP, hVa⟩, ⟨hbP, hIb⟩⟩ := hab P h
    obtain ⟨hlower, hupper⟩ := minimum_gap_bounds (prefix_support P) haP hVa hbP hIb
    exact ⟨mul_le_mul_of_nonneg_left hlower hs, mul_le_mul_of_nonneg_left hupper hs⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scaled_remainder_tendsto ha₀ haClock) (scaled_remainder_tendsto hb₀ hbClock)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection
