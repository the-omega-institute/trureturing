/- GID: D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/IntegralEulerFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/ciolan2021cyclotomicexponents]
   utility: none
   digest: Integral Euler factors respect addition of exponents and power substitution. -/

import D5.S1.Recurrence.Witt.PrimitiveEulerLedger
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section

namespace D5.S3.Arith.NumericalSemigroups.IntegralEulerFactors

open PowerSeries
open D5.S1.Recurrence.Witt.PrimitiveEulerLedger

private theorem factor_eq_expand_binomial (n : ℕ) (hn : n ≠ 0) (c : ℤ) :
    eulerFactor n c = expand n hn (rescale (-1) (binomialSeries ℤ (-c))) := by
  ext k
  simp [coeff_eulerFactor, coeff_expand, coeff_rescale, binomialSeries_coeff]

/-- Adding ledger exponents multiplies their Euler factors. -/
theorem factor_add (n : ℕ) (hn : n ≠ 0) (a b : ℤ) :
    eulerFactor n (a + b) = eulerFactor n a * eulerFactor n b := by
  simp only [factor_eq_expand_binomial n hn, neg_add, binomialSeries_add, map_mul]

/-- A nonpositive ledger entry gives an ordinary polynomial factor. -/
theorem factor_neg_nat (n : ℕ) (hn : n ≠ 0) (a : ℕ) :
    eulerFactor n (- (a : ℤ)) = (1 - X ^ n) ^ a := by
  simp [factor_eq_expand_binomial n hn, binomialSeries_nat, rescale_X, sub_eq_add_neg]

/-- A zero ledger entry has unit Euler factor. -/
theorem factor_zero (n : ℕ) (hn : n ≠ 0) : eulerFactor n 0 = 1 := by
  simpa using factor_neg_nat n hn 0

/-- Substitution by a positive power multiplies the factor index. -/
theorem expand_factor (k n : ℕ) (hk : k ≠ 0) (hn : n ≠ 0) (c : ℤ) :
    expand k hk (eulerFactor n c) = eulerFactor (k * n) c := by
  rw [factor_eq_expand_binomial n hn, factor_eq_expand_binomial (k * n) (mul_ne_zero hk hn),
    expand_mul _ _ n hn]

end D5.S3.Arith.NumericalSemigroups.IntegralEulerFactors
