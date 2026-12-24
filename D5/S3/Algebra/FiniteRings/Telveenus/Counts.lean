/- GID: D5/S3/Algebra/FiniteRings/Telveenus/Counts
   generality: I
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/Counts
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.GroupTheory.Index, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Exact degree-three permutation and complete permutation counts over Telveenus's ring follow from the prime factors of each modulus greater than two. -/

import D5.S3.Algebra.FiniteRings.Telveenus.PolynomialCounts
import D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo
import D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree
import D5.S3.Algebra.FiniteRings.Telveenus.Unramified
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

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

namespace D5.S3.Algebra.FiniteRings.Telveenus.Kernels

open scoped BigOperators
open D5.S3.Algebra.FiniteRings.Telveenus.Reduction (coefficientReduction coefficientReduction_surjective
  quadReduction quadReduction_surjective)
open D5.S3.Algebra.FiniteRings.Telveenus.Quadratic (S Factor)

/-- Multiply the factorwise cardinality identities before cancelling the residue product. -/
theorem prod_kernel_eq_div {ι : Type*} [Fintype ι] (q K r : ι → ℕ)
    (hq : ∀ i, q i ≠ 0) (h : ∀ i, q i * K i = r i) :
    (∏ i, K i) = (∏ i, r i) / (∏ i, q i) := by
  have hprod : (∏ i, q i) * (∏ i, K i) = ∏ i, r i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h i
  have hpos : 0 < ∏ i, q i :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hq i)
  rw [← hprod]
  exact (Nat.mul_div_cancel_left _ hpos).symm

private theorem card_mul_card_ker {R k : Type*} [CommRing R] [CommRing k]
    (ρ : R →+* k) (hρ : Function.Surjective ρ) :
    Nat.card k * Nat.card (RingHom.ker ρ) = Nat.card R := by
  have hker : Nat.card ρ.toAddMonoidHom.ker = Nat.card (RingHom.ker ρ) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    change x ∈ ρ.toAddMonoidHom.ker ↔ x ∈ RingHom.ker ρ
    exact (AddMonoidHom.mem_ker (f := ρ.toAddMonoidHom)).trans
      (RingHom.mem_ker (f := ρ)).symm
  rw [← hker, mul_comm]
  exact AddSubgroup.card_ker_mul_card_of_surjective (f := ρ.toAddMonoidHom) hρ

/-- At a prime, multiply the residue field sizes of the local components.
The ramified factors have one field of size `p`. The inert factor has one field of
size `p ^ 2`, and the split factor has two fields of size `p`. -/
def residueCard (p : ℕ) : ℕ :=
  if p = 2 ∨ p = 3 then p else p * p

/-- The number of lifts of one coefficient with fixed residues in all local components
over `p ^ e`. A split factor contributes one scalar kernel for each component. -/
noncomputable def coefficientKernelCard (p e : ℕ) (he : 0 < e) : ℕ := by
  classical
  exact
    if p = 2 then Nat.card (RingHom.ker (RamifiedTwo.ramifiedQuadReduction e he))
    else if p = 3 then Nat.card (RingHom.ker (RamifiedThree.ramifiedQuadReduction e he))
    else if IsSquare (-3 : ZMod p) then
      let k := Nat.card (RingHom.ker (coefficientReduction p e he))
      k * k
    else Nat.card (RingHom.ker (quadReduction p e he))

private theorem residueCard_ne_zero {p : ℕ} (hp : p.Prime) : residueCard p ≠ 0 := by
  unfold residueCard
  split
  · exact hp.ne_zero
  · exact mul_ne_zero hp.ne_zero hp.ne_zero

/-- The residue product times the coefficient kernel product recovers the CRT factor size. -/
theorem residueCard_mul_coefficientKernelCard (p e : ℕ) (he : 0 < e) :
    residueCard p * coefficientKernelCard p e he = Nat.card (S (p ^ e)) := by
  classical
  by_cases h₂ : p = 2
  · subst p
    simpa [residueCard, coefficientKernelCard] using
      card_mul_card_ker (RamifiedTwo.ramifiedQuadReduction e he)
        (RamifiedTwo.ramifiedQuadReduction_surjective e he)
  by_cases h₃ : p = 3
  · subst p
    simpa [residueCard, coefficientKernelCard] using
      card_mul_card_ker (RamifiedThree.ramifiedQuadReduction e he)
        (RamifiedThree.ramifiedQuadReduction_surjective e he)
  rw [residueCard, if_neg (not_or.mpr ⟨h₂, h₃⟩)]
  by_cases hsplit : IsSquare (-3 : ZMod p)
  · rw [coefficientKernelCard, if_neg h₂, if_neg h₃, if_pos hsplit]
    let k := Nat.card (RingHom.ker (coefficientReduction p e he))
    have hscalar : p * k = p ^ e := by
      simpa only [k, Nat.card_zmod] using
        card_mul_card_ker (coefficientReduction p e he) (coefficientReduction_surjective p e he)
    change (p * p) * (k * k) = Nat.card (S (p ^ e))
    calc
      (p * p) * (k * k) = (p * k) * (p * k) := by ac_rfl
      _ = Nat.card (S (p ^ e)) := by rw [hscalar, Quadratic.card, pow_two]
  · rw [coefficientKernelCard, if_neg h₂, if_neg h₃, if_neg hsplit, ← pow_two p, ← Quadratic.card p]
    exact card_mul_card_ker (quadReduction p e he) (quadReduction_surjective p e he)

/-- Over any nonzero modulus, the product of coefficient kernel sizes is the size
of the quadratic algebra divided by the product of its local residue field sizes. -/
theorem prod_coefficientKernelCard_eq_div {n : ℕ} (hn : n ≠ 0) :
    (∏ p : n.primeFactors, coefficientKernelCard p (n.factorization p)
      (Quadratic.factorization_pos hn p)) =
      n ^ 2 / (∏ p : n.primeFactors, residueCard p) := by
  have hCRT : (∏ p : n.primeFactors, Nat.card (Factor p)) = n ^ 2 := by
    calc
      _ = Nat.card (∀ p : n.primeFactors, Factor p) := Nat.card_pi.symm
      _ = Nat.card (S n) := Nat.card_congr (Quadratic.equivPi hn).toEquiv.symm
      _ = n ^ 2 := Quadratic.card n
  rw [← hCRT]
  exact prod_kernel_eq_div
    (fun p : n.primeFactors => residueCard p)
    (fun p => coefficientKernelCard p (n.factorization p)
      (Quadratic.factorization_pos hn p))
    (fun p => Nat.card (Factor p))
    (fun p => residueCard_ne_zero (Nat.prime_of_mem_primeFactors p.property))
    (fun p => residueCard_mul_coefficientKernelCard p (n.factorization p)
      (Quadratic.factorization_pos hn p))

end D5.S3.Algebra.FiniteRings.Telveenus.Kernels

namespace D5.S3.Algebra.FiniteRings.Telveenus.PrimePowerCounts

open D5.S3.Algebra.FiniteRings.Telveenus.CubicCoefficients (CubicTuple tupleEval coefficient_card_eq_tuple_card
  permCount permZeroLeadingCount completeCount completeZeroLeadingCount)
open D5.S3.Algebra.FiniteRings.Telveenus.Kernels (coefficientKernelCard residueCard
  residueCard_mul_coefficientKernelCard)
open D5.S3.Algebra.FiniteRings.Telveenus.Unramified (split_perm_card split_perm_zero_leading_card
  split_complete_card split_complete_zero_leading_card inert_perm_card
  inert_perm_zero_leading_card inert_complete_card inert_complete_zero_leading_card)
open D5.S3.Algebra.FiniteRings.Telveenus.Quadratic (S Factor)
private theorem permCount_eq (R : Type*) [CommRing R] :
    permCount R = Nat.card {t : CubicTuple R // Function.Bijective (tupleEval t)} :=
  coefficient_card_eq_tuple_card (fun _ g => Function.Bijective g)

private theorem permZeroLeadingCount_eq (R : Type*) [CommRing R] :
    permZeroLeadingCount R =
      Nat.card {t : CubicTuple R // t.1 = 0 ∧ Function.Bijective (tupleEval t)} :=
  coefficient_card_eq_tuple_card (fun a g => a = 0 ∧ Function.Bijective g)

private theorem completeCount_eq (R : Type*) [CommRing R] :
    completeCount R = Nat.card {t : CubicTuple R //
      Function.Bijective (tupleEval t) ∧ Function.Bijective (fun x => tupleEval t x + x)} :=
  coefficient_card_eq_tuple_card
    (fun _ g => Function.Bijective g ∧ Function.Bijective (fun x => g x + x))

private theorem completeZeroLeadingCount_eq (R : Type*) [CommRing R] :
    completeZeroLeadingCount R = Nat.card {t : CubicTuple R // t.1 = 0 ∧
      Function.Bijective (tupleEval t) ∧ Function.Bijective (fun x => tupleEval t x + x)} :=
  coefficient_card_eq_tuple_card
    (fun a g => a = 0 ∧ Function.Bijective g ∧ Function.Bijective (fun x => g x + x))

/-- Multiply the residue-field weights of the local components, with one forbidden slope
for permutations and two for complete mappings. -/
noncomputable def residueWeight (p b : ℕ) : ℕ := by
  classical
  exact if p = 2 ∨ p = 3 then p * (p - b)
    else if IsSquare (-3 : ZMod p) then (p * (p - b)) ^ 2
    else p ^ 2 * (p ^ 2 - b)

/-- At three the unrestricted permutation count has an extra factor of two. -/
def permutationMultiplier (p : ℕ) : ℕ :=
  if p = 3 then 2 else 1

/-- The four coefficient-vector counts in the form used by the product identities. -/
structure CoefficientCounts (R : Type*) [CommRing R]
    (K multiplier permWeight completeWeight : ℕ) : Prop where
  perm : permCount R = (multiplier * K) * (K ^ 3 * permWeight)
  perm_zero : permZeroLeadingCount R = K ^ 3 * permWeight
  complete : completeCount R = K * (K ^ 3 * completeWeight)
  complete_zero : completeZeroLeadingCount R = K ^ 3 * completeWeight

section RamifiedNormalization

variable {R : Type*} [CommRing R]
private theorem card_eq_kernel_mul_residue {S : Type*} [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π) :
    Nat.card R = Nat.card (RingHom.ker π) * Nat.card S := by
  have hKer : Nat.card π.toAddMonoidHom.ker = Nat.card (RingHom.ker π) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      (AddMonoidHom.mem_ker (f := π.toAddMonoidHom)).trans (RingHom.mem_ker (f := π)).symm)
  rw [← hKer]
  exact (AddSubgroup.card_ker_mul_card_of_surjective (f := π.toAddMonoidHom) hπ).symm

/-- Normalize the ramified counts at two, where both complete counts are zero. -/
private theorem p2_local_counts (e : ℕ) (he : 0 < e) :
    CoefficientCounts (RamifiedTwo.RamifiedQuad e)
      (Nat.card (RingHom.ker (RamifiedTwo.ramifiedQuadReduction e he))) 1 (2 * (2 - 1)) (2 * (2 - 2)) := by
  let π := RamifiedTwo.ramifiedQuadReduction e he
  let K := Nat.card (RingHom.ker π)
  change CoefficientCounts (RamifiedTwo.RamifiedQuad e) K 1 (2 * (2 - 1)) (2 * (2 - 2))
  have hK : K = 2 ^ (2 * e - 1) := RamifiedTwo.ramifiedQuadReduction_ker_card e he
  have hSize : (2 ^ e : ℕ) ^ 2 = K * 2 := by
    rw [← RamifiedTwo.ramifiedQuad_card e]
    simpa only [Nat.card_zmod] using
      card_eq_kernel_mul_residue π (RamifiedTwo.ramifiedQuadReduction_surjective e he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [permCount_eq, RamifiedTwo.p2_perm_card e he, ← hK, hSize]
    change K * 2 * K ^ 3 = (1 * K) * (K ^ 3 * (2 * 1))
    ring
  · rw [permZeroLeadingCount_eq, RamifiedTwo.p2_perm_zero_leading_card e he, ← hK, hSize]
    change K * 2 * K ^ 2 = K ^ 3 * (2 * 1)
    ring
  · simpa only [completeCount_eq, Nat.sub_self, mul_zero] using RamifiedTwo.p2_complete_card e he
  · simpa only [completeZeroLeadingCount_eq, Nat.sub_self, mul_zero] using
      RamifiedTwo.p2_complete_zero_leading_card e he

/-- Normalize the ramified counts at three, where the permutation multiplier is two. -/
private theorem p3_local_counts (e : ℕ) (he : 0 < e) :
    CoefficientCounts (RamifiedThree.RamifiedQuad e)
      (Nat.card (RingHom.ker (RamifiedThree.ramifiedQuadReduction e he))) 2 (3 * (3 - 1)) (3 * (3 - 2)) := by
  let π := RamifiedThree.ramifiedQuadReduction e he
  let K := Nat.card (RingHom.ker π)
  change CoefficientCounts (RamifiedThree.RamifiedQuad e) K 2 (3 * (3 - 1)) (3 * (3 - 2))
  have hSize : Nat.card (RamifiedThree.RamifiedQuad e) = K * 3 := by
    simpa only [Nat.card_zmod] using
      card_eq_kernel_mul_residue π (RamifiedThree.ramifiedQuadReduction_surjective e he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [permCount_eq, RamifiedThree.p3_perm_card e he, hSize]
    change K * 3 * (4 * K ^ 3) = (2 * K) * (K ^ 3 * (3 * 2))
    ring
  · rw [permZeroLeadingCount_eq, RamifiedThree.p3_perm_zero_leading_card e he, hSize]
    change K * 3 * (2 * K ^ 2) = K ^ 3 * (3 * 2)
    ring
  · rw [completeCount_eq, RamifiedThree.p3_complete_card e he, hSize]
    change K * 3 * K ^ 3 = K * (K ^ 3 * (3 * 1))
    ring
  · rw [completeZeroLeadingCount_eq, RamifiedThree.p3_complete_zero_leading_card e he, hSize]
    change K * 3 * K ^ 2 = K ^ 3 * (3 * 1)
    ring

end RamifiedNormalization

private theorem primePower_mul (p : ℕ) {e : ℕ} (he : 0 < e) :
    p ^ e = p ^ (e - 1) * p := by
  calc
    p ^ e = p ^ (e - 1 + 1) := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt he)]
    _ = p ^ (e - 1) * p := pow_succ _ _

private theorem oddPrime_kernel (p : ℕ) {e : ℕ} (hp : p.Prime) (hgt : 3 < p)
    (he : 0 < e) : coefficientKernelCard p e he = (p ^ (e - 1)) ^ 2 := by
  have hram : ¬ (p = 2 ∨ p = 3) := by omega
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsize := residueCard_mul_coefficientKernelCard p e he
  rw [residueCard, if_neg hram] at hsize
  apply mul_left_cancel₀ (mul_ne_zero hp.ne_zero hp.ne_zero)
  calc
    (p * p) * coefficientKernelCard p e he = Nat.card (S (p ^ e)) := hsize
    _ = (p ^ e) ^ 2 := Quadratic.card (p ^ e)
    _ = (p * p) * (p ^ (e - 1)) ^ 2 := by
      rw [primePower_mul p he]
      ring

/-- Normalize the local tuple pre-counts over a prime-power quadratic algebra. -/
theorem primePower_counts (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    CoefficientCounts (S (p ^ e)) (coefficientKernelCard p e he)
      (permutationMultiplier p) (residueWeight p 1) (residueWeight p 2) := by
  classical
  by_cases h₂ : p = 2
  · subst p
    simpa [coefficientKernelCard, permutationMultiplier, residueWeight] using
      p2_local_counts e he
  by_cases h₃ : p = 3
  · subst p
    simpa [coefficientKernelCard, permutationMultiplier, residueWeight] using
      p3_local_counts e he
  have hgt : 3 < p := by
    have := hp.two_le
    omega
  have hram := not_or.mpr ⟨h₂, h₃⟩
  letI : Fact p.Prime := ⟨hp⟩
  rw [oddPrime_kernel p hp hgt he, permutationMultiplier, if_neg h₃]
  by_cases hsplit : IsSquare (-3 : ZMod p)
  · simp only [residueWeight, if_neg hram, if_pos hsplit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [permCount_eq, split_perm_card hgt he hsplit, primePower_mul p he]
      ring
    · rw [permZeroLeadingCount_eq, split_perm_zero_leading_card hgt he hsplit,
        primePower_mul p he]
      ring
    · rw [completeCount_eq, split_complete_card hgt he hsplit, primePower_mul p he]
      ring
    · rw [completeZeroLeadingCount_eq, split_complete_zero_leading_card hgt he hsplit,
        primePower_mul p he]
      ring
  · letI : Fact (¬ IsSquare (-3 : ZMod p)) := ⟨hsplit⟩
    simp only [residueWeight, if_neg hram, if_neg hsplit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [permCount_eq, inert_perm_card hgt he, primePower_mul p he]
      ring
    · rw [permZeroLeadingCount_eq, inert_perm_zero_leading_card hgt he, primePower_mul p he]
      ring
    · rw [completeCount_eq, inert_complete_card hgt he, primePower_mul p he]
      ring
    · rw [completeZeroLeadingCount_eq, inert_complete_zero_leading_card hgt he,
        primePower_mul p he]
      ring

/-- The unrestricted and zero-leading permutation and complete counts on a CRT factor. -/
theorem primeFactor_counts {n : ℕ} (hn : n ≠ 0) (p : n.primeFactors) :
    CoefficientCounts (Factor p)
      (coefficientKernelCard p (n.factorization p) (Quadratic.factorization_pos hn p))
      (permutationMultiplier p) (residueWeight p 1) (residueWeight p 2) :=
  primePower_counts p (n.factorization p) (Nat.prime_of_mem_primeFactors p.property)
    (Quadratic.factorization_pos hn p)

end D5.S3.Algebra.FiniteRings.Telveenus.PrimePowerCounts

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

private theorem prod_three_multiplier {n : ℕ} (hn : n ≠ 0) :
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
