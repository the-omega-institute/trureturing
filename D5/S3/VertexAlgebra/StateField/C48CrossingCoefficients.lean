/- GID: D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CrossingCoefficients
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Symmetric crossing coefficients are binomial moments of lower product grades. -/

module

import OmegaBuild.Commands
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial

/-! The product-channel coefficient extraction for a symmetric genus-zero
numerator with pole order six. The extraction proof is due to lexa-ms,
C48CrossingCoefficients.lean at `64e8a6e1e7d9952a3fbbaa957c149a787fe2607e`. -/

compile_only_with_mathlib

set_option autoImplicit false

@[expose] public section

namespace D5.S3.VertexAlgebra.StateField.C48CrossingCoefficients

open PowerSeries
open scoped BigOperators

/-- The expansion of `(1 - X)^r` at zero, with an integer exponent. -/
noncomputable def oneSubPow (r : ℤ) : PowerSeries ℂ :=
  rescale (-1) (binomialSeries ℂ r)

private theorem oneSubPow_add (r s : ℤ) :
    oneSubPow (r + s) = oneSubPow r * oneSubPow s := by
  simp only [oneSubPow, binomialSeries_add, map_mul]

private theorem oneSubPow_nat (r n : ℕ) :
    coeff n (oneSubPow (r : ℤ)) = (-1 : ℂ) ^ n * (r.choose n : ℂ) := by
  rw [oneSubPow, coeff_rescale, binomialSeries_coeff, Ring.choose_natCast]
  simp

private theorem centered_coeff (r : ℕ) (hr : 0 < r) :
    coeff r ((1 + X) * oneSubPow (2 * (r : ℤ) - 1)) = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show 2 * ((s + 1 : ℕ) : ℤ) - 1 = ((2 * s + 1 : ℕ) : ℤ) by omega,
    add_mul, one_mul, map_add, coeff_succ_X_mul, oneSubPow_nat, oneSubPow_nat,
    Nat.choose_symm_half s,
    pow_succ]
  ring

/-- The product-channel weight for the symmetric coordinate `h`, at a grade
drop `s`. The extraction theorem uses only positive drops. -/
def crossingDropWeight (h s : ℕ) : ℂ :=
  ((s + (h - 3)).choose (2 * (h - 3)) : ℂ) +
    (((s + (h - 3)) - 1).choose (2 * (h - 3)) : ℂ)

private theorem negative_kernel_coeff (r d : ℕ) :
    coeff d (oneSubPow (-((r + 1 : ℕ) : ℤ))) = ((d + r).choose r : ℂ) := by
  rw [oneSubPow, ← rescale_neg_one_invOneSubPow, coeff_rescale, coeff_rescale]
  simp only [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, add_comm r d]

/-- The signed binomial weights in the ordinary Borcherds relation with
negative iterate index `-(r + 1)`. -/
theorem signed_choose_negative (r d : ℕ) :
    (-1 : ℂ) ^ d * ((Ring.choose (-((r + 1 : ℕ) : ℤ)) d : ℤ) : ℂ) =
      ((d + r).choose r : ℂ) := by
  simpa only [oneSubPow, coeff_rescale, binomialSeries_coeff, zsmul_eq_mul, mul_one] using
    negative_kernel_coeff r d

private theorem crossing_kernel_coeff (h : ℕ) (hh : 4 ≤ h) (d : ℕ) :
    coeff d ((1 + X) * oneSubPow (5 - 2 * (h : ℤ))) =
      crossingDropWeight h (d + (h - 3)) := by
  let r := 2 * (h - 3)
  have exponent : 5 - 2 * (h : ℤ) = -((r + 1 : ℕ) : ℤ) := by dsimp [r]; omega
  rw [exponent]
  cases d with
  | zero =>
    rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, negative_kernel_coeff]
    have hr : r - 1 < r := by dsimp [r]; omega
    simp only [crossingDropWeight, zero_add]
    change (r.choose r : ℂ) = ((h - 3 + (h - 3)).choose r : ℂ) +
      (((h - 3 + (h - 3)) - 1).choose r : ℂ)
    rw [← two_mul, Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, add_zero]
  | succ d =>
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, negative_kernel_coeff, negative_kernel_coeff]
    unfold crossingDropWeight
    rw [show d.succ + (h - 3) + (h - 3) = d.succ + r by dsimp [r]; omega,
      show d.succ + r - 1 = d + r by omega]

/-- Every symmetric numerator coordinate `h ≥ 4` is a binomial moment of the
product coefficients of grades `3` through `p - h + 3`. -/
theorem crossing_eq_product_moment (p h : ℕ) (hh : 4 ≤ h) (hp : h ≤ p)
    (c : Fin (p + 1) → ℂ) (product : PowerSeries ℂ)
    (expanded : product = ∑ i : Fin (p + 1),
      C (c i) * X ^ (p - i.val) * oneSubPow (2 * (i.val : ℤ) - 6)) :
    c ⟨h, by omega⟩ = ∑ d ∈ Finset.range (p - h + 1),
      crossingDropWeight h (p - (d + 3)) * coeff d product := by
  let kernel : PowerSeries ℂ := (1 + X) * oneSubPow (5 - 2 * (h : ℤ))
  have convolution : coeff (p - h) (product * kernel) =
      ∑ d ∈ Finset.range (p - h + 1),
        crossingDropWeight h (p - (d + 3)) * coeff d product := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun d e => coeff d product * coeff e kernel)]
    apply Finset.sum_congr rfl
    intro d hd
    have bound := Finset.mem_range.mp hd
    rw [show coeff (p - h - d) kernel = crossingDropWeight h (p - (d + 3)) by
      dsimp only [kernel]
      rw [crossing_kernel_coeff h hh]
      congr 1
      omega, mul_comm]
  rw [← convolution, expanded, Finset.sum_mul, map_sum]
  have term (i : Fin (p + 1)) :
      coeff (p - h) (C (c i) * X ^ (p - i.val) * oneSubPow (2 * (i.val : ℤ) - 6) * kernel) =
        if i = ⟨h, by omega⟩ then c i else 0 := by
    have exponent : oneSubPow (2 * (i.val : ℤ) - 6) * kernel =
        (1 + X) * oneSubPow (2 * ((i.val : ℤ) - (h : ℤ)) - 1) := by
      dsimp only [kernel]
      rw [mul_left_comm, ← oneSubPow_add]
      congr 2
      omega
    rw [mul_assoc, mul_assoc, exponent, coeff_C_mul, coeff_X_pow_mul']
    have hi : i.val ≤ p := Nat.le_of_lt_succ i.isLt
    by_cases below : i.val < h
    · rw [ite_eq_right (by omega), ite_eq_right (fun e => below.ne (congrArg Fin.val e)), mul_zero]
    · rw [ite_eq_left (by omega), show p - h - (p - i.val) = i.val - h by omega]
      by_cases equal : i.val = h
      · rw [ite_eq_left (Fin.ext equal), equal]
        simp only [Nat.sub_self, sub_self, add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero,
          oneSubPow, coeff_rescale, binomialSeries_coeff, pow_zero, Ring.choose_zero_right,
          one_smul, one_mul, mul_one]
      · rw [ite_eq_right (fun e => equal (congrArg Fin.val e)),
          show 2 * ((i.val : ℤ) - (h : ℤ)) - 1 = 2 * ((i.val - h : ℕ) : ℤ) - 1 by omega,
          centered_coeff _ (by omega), mul_zero]
  simp_rw [term]
  simp

#print axioms oneSubPow
#print axioms crossingDropWeight
#print axioms signed_choose_negative
#print axioms crossing_eq_product_moment

run_cmd do
  for name in [``oneSubPow, ``crossingDropWeight, ``signed_choose_negative,
      ``crossing_eq_product_moment] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end D5.S3.VertexAlgebra.StateField.C48CrossingCoefficients
