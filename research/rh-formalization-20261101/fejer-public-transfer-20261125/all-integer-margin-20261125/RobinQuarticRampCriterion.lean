import RobinWeightedRamp
import RobinWeightedTailConverse
import D5.S3.Weil.Mertens.IntegratedExplicit.RobinActualWeightedBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology
open D5.S3.Arith.Robin.Analytic.RHSharpArithmeticEnvelope (D)
open D5.S3.Arith.Robin.CompleteMertensPeak (psiErrorKernel)
open D5.S3.Weil.Mertens.RobinWeightedRamp (R u ramp_eq_neg_weightedTail quartic_ramp_le_sharp)
open D5.S3.Weil.Mertens.WeightedTailTransport (weightedTail)
open D5.S3.Weil.Mertens.IntegratedExplicit.RobinWeightedZeroLaplace (actual_weighted_tail_lower)
open D5.S3.Weil.Mertens.IntegratedExplicit.RHSharpActualEnvelope (on_line)

namespace RobinQuarticRampCriterion

private theorem ramp_eq_scaled_tail {x : ℝ} (hx : 2 ≤ x) :
    R x = -(Real.sqrt x * (D x * weightedTail psiErrorKernel x)) := by
  rw [ramp_eq_neg_weightedTail hx]
  unfold u D
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  rw [← mul_assoc, ← mul_assoc, hs, neg_mul]

/-- The actual Robin weighted tail is detected by one-sided samples
on integer fourth powers. -/
theorem rh_iff_quartic_ramp_bounded :
    RiemannHypothesis ↔ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      max (R ((n : ℝ) ^ 4)) 0 ≤ C * (n : ℝ) ^ 2 := by
  constructor
  · intro h
    refine ⟨3, ?_⟩
    filter_upwards [eventually_ge_atTop (6 : ℕ)] with n hn
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by positivity
    let x := (n : ℝ) ^ 4
    have hx6 : (6 : ℝ) ^ 4 ≤ x := pow_le_pow_left₀ (by norm_num) hn' 4
    have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 6 ^ 4).trans hx6
    have hxe : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans (by linarith only [hx6])
    have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith only [hx2])).2 hxe
    have hs : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx2])
    have hlog : 1 / Real.log x ≤ 1 := (div_le_one (by linarith only [hl])).2 hl
    have hroot : 2 / Real.sqrt x ≤ 2 := (div_le_iff₀ (by linarith only [hs])).2 (by linarith only [hs])
    have hforward := actual_weighted_tail_lower (on_line h) hx2
    change -((1/20 : ℝ) * (1+1/Real.log x)+2/Real.sqrt x) ≤
      D x * weightedTail psiErrorKernel x at hforward
    have htail : -3 ≤ D x * weightedTail psiErrorKernel x := by
      linarith only [hforward,hlog,hroot]
    have hR := mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg x)
    have hsquare : Real.sqrt x = (n : ℝ) ^ 2 := by
      change Real.sqrt ((n : ℝ) ^ 4) = _
      rw [show (n : ℝ)^4 = ((n : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    change max (R x) 0 ≤ 3 * (n : ℝ) ^ 2
    rw [← hsquare, ramp_eq_scaled_tail hx2]
    exact max_le (by linarith only [hR]) (by positivity)
  · rintro ⟨C,hC⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hC
    let J := max N 6
    apply RobinWeightedTailConverse.rh_of_eventually_normalized_weighted_tail_lower
    refine ⟨C+5, eventually_atTop.mpr ⟨(J : ℝ)^4, ?_⟩⟩
    intro x hx
    have hJ : (6 : ℝ) ≤ J := by exact_mod_cast (le_max_right N (6 : ℕ))
    have hxJ : (6 : ℝ) ^ 4 ≤ x := (pow_le_pow_left₀ (by norm_num) hJ 4).trans hx
    have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 6 ^ 4).trans hxJ
    let t := Real.sqrt (Real.sqrt x)
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have hpow : t^4 = x := by
      rw [show t^4 = (t^2)^2 by ring]
      change (Real.sqrt (Real.sqrt x)^2)^2 = _
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith only [hx2])]
    let n := ⌊t⌋₊
    have hJt : (J : ℝ) ≤ t := by
      by_contra! h
      exact (not_lt_of_ge hx) (hpow ▸ pow_lt_pow_left₀ h ht (by decide : 4 ≠ 0))
    have hJn : J ≤ n := Nat.le_floor hJt
    have hn6 : 6 ≤ n := (le_max_right N 6).trans hJn
    have hNn : N ≤ n := (le_max_left N 6).trans hJn
    have hlow : (n : ℝ)^4 ≤ x := hpow ▸ pow_le_pow_left₀ (by positivity) (Nat.floor_le ht) 4
    have hhi : x ≤ ((n : ℝ)+1)^4 :=
      hpow ▸ (pow_lt_pow_left₀ (Nat.lt_floor_add_one t) ht (by decide : 4 ≠ 0)).le
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : 0 < (n : ℝ)+1 := by positivity
    have ha : max (R ((n : ℝ)^4)) 0 / (n : ℝ)^2 ≤ C :=
      (div_le_iff₀ (pow_pos hn0 2)).2 (hN n hNn)
    have hb : max (R (((n : ℝ)+1)^4)) 0 / ((n : ℝ)+1)^2 ≤ C := by
      apply (div_le_iff₀ (pow_pos hn1 2)).2
      exact_mod_cast hN (n+1) (by omega)
    have hbound := (quartic_ramp_le_sharp hn6 ⟨hlow,hhi⟩).trans
      (mul_le_mul_of_nonneg_right (add_le_add (max_le ha hb) le_rfl) (Real.sqrt_nonneg x))
    have hr := (le_max_left (R x) 0).trans hbound
    rw [ramp_eq_scaled_tail hx2] at hr
    have hr' : Real.sqrt x * (-(D x * weightedTail psiErrorKernel x)) ≤
        Real.sqrt x * (C+5) := by
      calc
        _ = -(Real.sqrt x * (D x * weightedTail psiErrorKernel x)) := mul_neg _ _
        _ ≤ (C+5) * Real.sqrt x := hr
        _ = _ := mul_comm _ _
    have hcancel := le_of_mul_le_mul_left hr' (Real.sqrt_pos.2 (by linarith only [hx2]))
    linarith only [hcancel]

end RobinQuarticRampCriterion

#print axioms RobinQuarticRampCriterion.rh_iff_quartic_ramp_bounded
