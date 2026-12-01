import D5.S3.Weil.Mertens.RobinWeightedRamp

/-! Exact signature, axiom, and boundary checks for the weighted Robin ramp. -/

open Real Set Finset
open D5.S3.Arith.Robin.CompleteMertensPeak (psiErrorKernel)
open D5.S3.Weil.Mertens.WeightedTailWindowMass (weightedNegativeMass)
open D5.S3.Weil.Mertens.RobinWeightedRamp
open scoped BigOperators

#check u
#check R
#check ramp_eq_neg_weightedTail
#check ramp_eq_sum
#check ramp_chord
#check mass_le_of_cell
#check quartic_mass_le
#print axioms ramp_eq_neg_weightedTail
#print axioms ramp_eq_sum
#print axioms ramp_chord
#print axioms mass_le_of_cell
#print axioms quartic_mass_le

-- At the integer where the first nonzero Mangoldt coefficient enters, its ramp is zero.
example : R 2 = 2 - u 2 * (log (log 2) + eulerMascheroniConstant) := by
  rw [ramp_eq_sum (N := 2) (le_refl 2) (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  have h : u 2 ≠ 0 := mul_ne_zero (by norm_num) (log_pos (by norm_num)).ne'
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, div_self h]
  simp only [sub_self, max_self, mul_zero, zero_sub]
  ring

-- Exact specialization of the bound on the first eligible cell.
example :
    weightedNegativeMass psiErrorKernel 1296 2401 ≤
      (1105 / 1296 : ℝ) * ((max (R 1296) 0 + max (R 2401) 0) / 36 + 675) := by
  convert quartic_mass_le (n := 6) (c := 1296) (d := 2401)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

-- Both endpoints lie strictly inside the full cell.
example :
    weightedNegativeMass psiErrorKernel 1400 2200 ≤
      (800 / 1296 : ℝ) * ((max (R 1296) 0 + max (R 2401) 0) / 36 + 675) := by
  convert quartic_mass_le (n := 6) (c := 1400) (d := 2200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num
