/- GID: D5/S3/Arith/Robin/AllSupport/PressureTail
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/AllSupport/PressureTail
   mirror-E: none(waiver:analytic-prime-cost-estimate)
   anchors: []
   utility: none
   digest: The actual integer pressure is between same-height Chebyshev tail bounds. -/

import D5.S3.Arith.Robin.AllSupport.Cost
import D5.S3.Arith.Robin.ActualTwoPriceDefect

/-! At a real pricing height, the global optimizing integer supplies the upper pressure bound.
The prefix lcm at the same price supplies the lower bound with a controlled loss. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.AllSupport

open Finset Real
open scoped BigOperators
open D5.S3.Arith.GoldenResourceOptimalInteger
  (goldenResourceObjective golden_resource_sigma_identity)
open ActualTwoPriceDefect
  (W price pressure pressure_maximal_spec maximalInteger maximalInteger_spec)
open OriginalEndpointPrimeTail (eulerMass layerTail tail log_sigma_div_eq_eulerMass_sub_tail)
open ThetaTailRobinWitness (theta_tail_mertens_robin)
open LcmRobinResponse (lcm_tail_bound)

/-- The pressure at the prescribed price, centered by the continuous Mertens term. -/
def centeredPressure (x : ℝ) : ℝ :=
  pressure (price x) + x * price x - (eulerMascheroniConstant + log (log x))

private theorem arbitrary_height_ledger {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 2 ≤ x) :
    eulerMascheroniConstant + log (log x) + (log n - x) * price x - W n =
      primeCost x + thetaTail x + exponentDefect n x + logarithmicRemainder n +
        omittedEulerCorrection n := by
  have hdef := exponent_defect_eq n hx
  have hproxy := log_sigma_eq_actual_proxy hn x
  have homit := omitted_euler_correction_eq n
  have htheta : -thetaTail x = Mertens.E₂p x - (Chebyshev.theta x - x) / (x * log x) :=
    (theta_tail_mertens_robin x hx).2.1
  rw [Mertens.E₂p, ← Nat.primesLE_eq_filter_Ioc_zero] at htheta
  change W n = -(∑ p ∈ n.primeFactors, Mertens.M_eq_summand p) +
    (∑ p ∈ n.primeFactors, exponentProxy x p (n.factorization p)) +
    log n / (x * log x) - logarithmicRemainder n at hproxy
  simp only [price, div_eq_mul_inv, one_mul, sub_mul] at hdef hproxy htheta ⊢
  linarith only [hdef, hproxy, homit, htheta]

private theorem prefix_lcm_same_height {x : ℝ} (hx : 10000 ≤ x) :
    -thetaTail x - (6 / sqrt x + 4 / x) ≤ centeredPressure x := by
  let n := Nat.lcmUpto ⌊x⌋₊
  have hn : 0 < n := Nat.lcmUpto_pos _
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hnPrimes : n.primeFactors = Nat.primesLE ⌊x⌋₊ := Nat.primeFactors_lcmUpto _
  have hnLog : log (n : ℝ) = Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hEuler : eulerMass n =
      (∑ p ∈ n.primeFactors, (1 : ℝ) / p) - ∑ p ∈ n.primeFactors, Mertens.M_eq_summand p := by
    unfold eulerMass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [Mertens.M_eq_summand, ite_eq_left (Nat.prime_of_mem_primeFactors hp), one_div]
    ring
  have hW : W n = eulerMascheroniConstant + log (log x) + Mertens.E₂p x -
      omittedEulerCorrection n - tail n := by
    have he := log_sigma_div_eq_eulerMass_sub_tail hn
    change W n = _ at he
    rw [hEuler, hnPrimes] at he
    have homit := omitted_euler_correction_eq n
    rw [hnPrimes] at homit
    rw [Mertens.E₂p, ← Nat.primesLE_eq_filter_Ioc_zero]
    linarith only [he, homit]
  have hTail : tail n ≤ 4 / sqrt x := by
    unfold tail layerTail
    rw [hnPrimes, Nat.primesLE_eq_filter_Ioc_zero, sum_neg_distrib]
    have hf (p : ℕ) (hp : p ∈ LcmRobinResponse.primeCutoff x) :
        n.factorization p = p.log ⌊x⌋₊ :=
      Nat.factorization_lcmUpto _ (mem_filter.mp hp).2
    exact (le_of_eq (congrArg Neg.neg (sum_congr rfl fun p hp => by
      rw [hf p hp, inv_pow, LcmRobinResponse.tailFactor, one_div]))).trans (lcm_tail_bound hx)
  have hOmitted : omittedEulerCorrection n ≤ 4 / x := by
    have h := (abs_le.mp (Mertens.sum_M_eq_summand_le' hx2)).2
    rw [omitted_euler_correction_eq, hnPrimes, Nat.primesLE_eq_filter_Ioc_zero, sum_filter]
    rw [Mertens.γ.eq_eulerMascheroni] at h
    have hsum : (∑ p ∈ Ioc 0 ⌊x⌋₊, if p.Prime then Mertens.M_eq_summand p else 0) =
        ∑ p ∈ Ioc 0 ⌊x⌋₊, Mertens.M_eq_summand p := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [Mertens.M_eq_summand, hp]
    rw [hsum]
    linarith only [h]
  have hGap : (Chebyshev.psi x - Chebyshev.theta x) / (x * log x) ≤ 2 / sqrt x := by
    apply (div_le_iff₀ (mul_pos hx0 hl)).mpr
    have hg := Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ x)
    have heq : 2 / sqrt x * (x * log x) = 2 * sqrt x * log x := by
      field_simp [hs.ne']
      nlinarith [sq_sqrt hx0.le]
    rwa [heq]
  have hTheta : -thetaTail x = Mertens.E₂p x - (Chebyshev.theta x - x) / (x * log x) :=
    (theta_tail_mertens_robin x hx2).2.1
  have hp := ActualTwoPriceDefect.price_pos (show 1 < x by linarith)
  have hTrial : W n - price x * log n ≤ pressure (price x) := by
    have hh := le_csSup (pressure_maximal_spec hp).1
      (show ∃ m : ℕ, 1 ≤ m ∧
          goldenResourceObjective (price x) n = goldenResourceObjective (price x) m from
        ⟨n, hn, rfl⟩)
    rw [golden_resource_sigma_identity (price x) hn] at hh
    exact hh
  rw [hW, hnLog] at hTrial
  simp only [centeredPressure, price, div_eq_mul_inv, one_mul, sub_mul]
    at hGap hTheta hTrial hTail hOmitted ⊢
  linarith only [hTail, hOmitted, hGap, hTheta, hTrial]

/-- The actual Robin pressure at price \(1/(x\log x)\) lies below the negative
Chebyshev tail by at least the all-support prime cost. Testing the prefix lcm
at the same price controls the difference from above. -/
theorem centered_pressure_tail_bounds {x : ℝ} (hx : 10000 ≤ x) :
    primeCost x ≤ -thetaTail x - centeredPressure x ∧
      -thetaTail x - centeredPressure x ≤ 6 / sqrt x + 4 / x := by
  have hq := ActualTwoPriceDefect.price_pos (show 1 < x by linarith)
  let n := maximalInteger (price x)
  have hn : 0 < n := (maximalInteger_spec hq).1
  have hprice := (pressure_maximal_spec hq).2
  change pressure (price x) = goldenResourceObjective (price x) n at hprice
  rw [golden_resource_sigma_identity (price x) hn] at hprice
  change pressure (price x) = W n - price x * log n at hprice
  have hx2 : 2 ≤ x := by linarith
  refine ⟨?_, by linarith only [prefix_lcm_same_height hx]⟩
  have hledger := arbitrary_height_ledger hn hx2
  unfold centeredPressure
  rw [hprice]
  linarith only [hledger, exponent_defect_nonneg n hx2, logarithmic_remainder_nonneg n,
    omitted_euler_correction_nonneg n]

end D5.S3.Arith.Robin.AllSupport
