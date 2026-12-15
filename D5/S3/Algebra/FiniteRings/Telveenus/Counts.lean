import D5.S3.Algebra.FiniteRings.Telveenus.PrimePowerCounts
import D5.S3.PrimeForms.Splitting.EisensteinCriterion

/-!
# Exact cubic counts for Telveenus's question

In the ring of arXiv:2608.09136v2, §4 (issue #44463), a pair `(w, a)` represents
`w + a(i + j + k)` and the generator squares to `-3`. This gives the quadratic
algebra `S n`. The counts are of formal polynomials of degree three.

The coefficient kernel size `K` is the product of the prime-power kernel sizes.
It equals `n^2` divided by the product of the residue field sizes with multiplicity.
For `b = 1` (permutation) or `b = 2` (complete), the contribution at a prime
`p ∣ n` is `p * (p - b)` at 2 or 3, `(p * (p - b))^2` at split primes, and
`p^2 * (p^2 - b)` at inert primes. Away from 2 and 3 the split test
`IsSquare (-3 : ZMod p)` is equivalent to `p % 3 = 1`.
-/

namespace D5.S3.Algebra.FiniteRings.Telveenus

open scoped BigOperators
open D5.S3.Algebra.FiniteRings.Telveenus.Quadratic (S Factor factorization_pos)
open D5.S3.Algebra.FiniteRings.Telveenus.Kernels
  (coefficientKernelCard prod_coefficientKernelCard_eq_div residueCard)
open D5.S3.Algebra.FiniteRings.Telveenus.CubicCoefficients
  (completeCount completeZeroLeadingCount permCount permZeroLeadingCount)
open D5.S3.Algebra.FiniteRings.Telveenus.PrimePowerCounts
  (CoefficientCounts permutationMultiplier primeFactor_counts residueWeight)

/-- The product of the permutation weights of the residue fields above `p`. -/
noncomputable def permutationContribution (p : ℕ) : ℕ :=
  residueWeight p 1

/-- The product of the complete weights of the residue fields above `p`. -/
noncomputable def completeContribution (p : ℕ) : ℕ :=
  residueWeight p 2

theorem prod_three_multiplier {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, if p = 3 then (2 : ℕ) else 1) =
      if 3 ∣ n then 2 else 1 := by
  by_cases h : 3 ∣ n
  · have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hn⟩
    rw [if_pos h]
    calc
      _ = (if (3 : ℕ) = 3 then (2 : ℕ) else 1) :=
        Finset.prod_eq_single_of_mem 3 hmem fun p _ hp => if_neg hp
      _ = 2 := if_pos rfl
  · rw [if_neg h]
    refine Finset.prod_eq_one fun p hp => if_neg ?_
    rintro rfl
    exact h (Nat.dvd_of_mem_primeFactors hp)

/-- Away from two and three, the two weights can be computed using `p % 3`. -/
theorem contributions_mod_three {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    permutationContribution p =
      (if p % 3 = 1 then (p * (p - 1)) ^ 2 else p ^ 2 * (p ^ 2 - 1)) ∧
    completeContribution p =
      (if p % 3 = 1 then (p * (p - 2)) ^ 2 else p ^ 2 * (p ^ 2 - 2)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hram : ¬ (p = 2 ∨ p = 3) := not_or.mpr ⟨h₂, h₃⟩
  have hsplit := D5.S3.PrimeForms.Splitting.EisensteinCriterion.neg_three_isSquare_iff p h₂ h₃
  by_cases hmod : p % 3 = 1
  · simp only [permutationContribution, completeContribution, residueWeight, if_neg hram, if_pos (hsplit.mpr hmod),
      if_pos hmod, and_self]
  · have hnonsquare : ¬ IsSquare (-3 : ZMod p) := fun hs => hmod (hsplit.mp hs)
    simp only [permutationContribution, completeContribution, residueWeight, if_neg hram, if_neg hnonsquare,
      if_neg hmod, and_self]

/-- Factor the difference between the unrestricted product and the product with top
coefficient zero in every coordinate. The identity uses natural-number subtraction. -/
private theorem prod_sub_prod {ι : Type*} [Fintype ι]
    (K weight multiplier unrestricted zeroLeading : ι → ℕ)
    (hU : ∀ i, unrestricted i = (multiplier i * K i) * zeroLeading i)
    (hZ : ∀ i, zeroLeading i = K i ^ 3 * weight i) :
    (∏ i, unrestricted i) - (∏ i, zeroLeading i) =
      (∏ i, K i) ^ 3 * ((∏ i, multiplier i) * (∏ i, K i) - 1) * (∏ i, weight i) := by
  have hUnrestricted : (∏ i, unrestricted i) =
      ((∏ i, multiplier i) * (∏ i, K i)) * (∏ i, zeroLeading i) := by
    simp_rw [hU]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := multiplier)]
  have hZeroLeading : (∏ i, zeroLeading i) = (∏ i, K i) ^ 3 * (∏ i, weight i) := by
    simp_rw [hZ]
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  calc
    _ = ((∏ i, multiplier i) * (∏ i, K i) - 1) * (∏ i, zeroLeading i) := by
      rw [hUnrestricted, Nat.sub_mul, one_mul]
    _ = _ := by
      rw [hZeroLeading]
      ac_rfl

private noncomputable abbrev factorKernel {n : ℕ} (hn : n ≠ 0) (p : n.primeFactors) : ℕ :=
  coefficientKernelCard p (n.factorization p) (factorization_pos hn p)

private theorem factorCounts {n : ℕ} (hn : n ≠ 0) (p : n.primeFactors) :
    CoefficientCounts (Factor p) (factorKernel hn p) (permutationMultiplier p)
      (permutationContribution p) (completeContribution p) := by
  simpa only [factorKernel, residueWeight, permutationContribution, completeContribution] using
    primeFactor_counts hn p

private theorem prod_permutationMultiplier {n : ℕ} (hn : n ≠ 0) :
    (∏ p : n.primeFactors, permutationMultiplier p) = (if 3 ∣ n then 2 else 1) :=
  (Finset.prod_coe_sort (s := n.primeFactors) (f := permutationMultiplier)).trans
    (prod_three_multiplier hn)

/-- Count exact cubic polynomials whose evaluation permutes the T-quaternion ring. -/
theorem cubic_permutation_card {n : ℕ} (hn : 2 < n) :
    let K := n ^ 2 / (∏ p : n.primeFactors, residueCard p)
    let η : ℕ := if 3 ∣ n then 2 else 1
    Nat.card {f : Polynomial (S n) // f.natDegree = 3 ∧ Function.Bijective f.eval} =
      K ^ 3 * (η * K - 1) * (∏ p : n.primeFactors, permutationContribution p) := by
  have hn₀ : n ≠ 0 := (Nat.zero_lt_of_lt hn).ne'
  dsimp only
  rw [CubicCoefficients.cubic_permutation_crt_card hn₀]
  have hProduct := prod_sub_prod (factorKernel hn₀)
    (fun p => permutationContribution p) (fun p => permutationMultiplier p)
    (fun p => permCount (Factor p)) (fun p => permZeroLeadingCount (Factor p))
    (fun p => by
      rw [(factorCounts hn₀ p).perm_zero]
      exact (factorCounts hn₀ p).perm)
    (fun p => (factorCounts hn₀ p).perm_zero)
  have hKernel : (∏ p, factorKernel hn₀ p) = n ^ 2 / (∏ p : n.primeFactors, residueCard p) :=
    prod_coefficientKernelCard_eq_div hn₀
  rw [hKernel, prod_permutationMultiplier hn₀] at hProduct
  exact hProduct

/-- Count exact cubic polynomials for which both evaluation and evaluation after adding
`X` permute the T-quaternion ring. -/
theorem cubic_complete_card {n : ℕ} (hn : 2 < n) :
    let K := n ^ 2 / (∏ p : n.primeFactors, residueCard p)
    Nat.card {f : Polynomial (S n) // f.natDegree = 3 ∧ Function.Bijective f.eval ∧
      Function.Bijective (f + Polynomial.X).eval} =
      K ^ 3 * (K - 1) * (∏ p : n.primeFactors, completeContribution p) := by
  have hn₀ : n ≠ 0 := (Nat.zero_lt_of_lt hn).ne'
  dsimp only
  rw [CubicCoefficients.cubic_complete_crt_card hn₀]
  have hProduct := prod_sub_prod (factorKernel hn₀)
    (fun p => completeContribution p) (fun _ => 1)
    (fun p => completeCount (Factor p)) (fun p => completeZeroLeadingCount (Factor p))
    (fun p => by
      rw [one_mul, (factorCounts hn₀ p).complete_zero]
      exact (factorCounts hn₀ p).complete)
    (fun p => (factorCounts hn₀ p).complete_zero)
  have hKernel : (∏ p, factorKernel hn₀ p) = n ^ 2 / (∏ p : n.primeFactors, residueCard p) :=
    prod_coefficientKernelCard_eq_div hn₀
  rw [hKernel] at hProduct
  simpa only [Finset.prod_const_one, one_mul] using hProduct

end D5.S3.Algebra.FiniteRings.Telveenus
