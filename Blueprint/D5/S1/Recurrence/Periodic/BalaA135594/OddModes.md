# Bala A135594: exact odd-modulus modes

## Abstract

Exact odd-modulus A135594 finite mode theorem and period obstruction.

OEIS A135594 (Peter Bala, 7 May 2023) defines the normalized binomial transform of the positive secants. This actual native development imports the protected A000364 integer recurrence and proves the exact finite-mode identity by binomial convolution, telescoping and signed recurrence induction. At modulus 25 it refutes every divisor-of-totient pure period. It also proves prime-power eventual periodicity and pure periodicity at every prime congruent to three modulo four. At odd moduli normalization by the inverse of two is legitimate irrespective of a separate integrality proof. All endpoints direct Lean4.35 standard axioms. The dyadic integral operator and full prime-square obstruction family are separate work.

**Definition 1.1 (binomialConv).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.binomialConv`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.binomialConv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Hurwitz binomial convolution of coefficient sequences.

**Definition 1.2 (expMode).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.expMode`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.expMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact exponential sequence at a ring element.

**Definition 1.3 (oddAlternatingModes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.oddAlternatingModes`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.oddAlternatingModes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Finite alternating odd-base power sum.

**Theorem 1.4 (conv_exp_modes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_exp_modes`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_exp_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Binomial convolution adds the exponential bases.

**Theorem 1.5 (conv_add_right).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_add_right`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_add_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Right distributivity of the binomial convolution.

**Theorem 1.6 (conv_odd_modes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_odd_modes`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_odd_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Convolution of the finite alternating modes with an exponential.

**Theorem 1.7 (alternating_telescoping).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.alternating_telescoping`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.alternating_telescoping` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact alternating adjacent-pair telescoping identity.

**Theorem 1.8 (conv_odd_modes_cosh).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_odd_modes_cosh`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_odd_modes_cosh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Odd characteristic-length alternating modes invert the doubled cosh convolution.

**Theorem 1.9 (conv_cosh_even).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_cosh_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_cosh_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact reindexing of the even-index convolution, with zero odd contributions.

**Theorem 1.10 (secant_signed_step).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.secant_signed_step`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.secant_signed_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected A000364 recurrence reindexed and signed.

**Theorem 1.11 (odd_modes_even_sum).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.odd_modes_even_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.odd_modes_even_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite modes obey the exact even-index recurrence.

**Theorem 1.12 (signed_secant_eq_odd_modes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.signed_secant_eq_odd_modes`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.signed_secant_eq_odd_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Signed protected secant values coincide with finite odd-ring modes at every index.

**Definition 1.13 (balaNumerator).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaNumerator`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaNumerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal integer numerator of the OEIS A135594 defining binomial transform.

**Theorem 1.14 (bala_numerator_odd_modes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_numerator_odd_modes`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_numerator_odd_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite-mode expression for the source numerator in every ring with odd characteristic length and invertible two.

**Theorem 1.15 (bala_normalized_odd_modes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_normalized_odd_modes`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_normalized_odd_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalization by a unit representing two yields the exact residue mode sum.

**Definition 1.16 (balaLambda).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaLambda`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaLambda` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integral A135594 exponential mode base.

**Definition 1.17 (balaOddResidue).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaOddResidue`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaOddResidue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Normalized literal binomial transform modulo an odd integer.

**Definition 1.18 (balaModeSum).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaModeSum`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaModeSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer-base finite mode sum modulo the given modulus.

**Theorem 1.19 (bala_odd_residue_modes).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_odd_residue_modes`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_odd_residue_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All odd moduli and all indices satisfy the exact mode formula.

**Theorem 1.20 (bala_mod25_exact_counterexample).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_mod25_exact_counterexample`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_mod25_exact_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual normalized source residues at indices one and twenty-one are zero and twenty.

**Theorem 1.21 (bala_mod25_no_totient_divisor_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_mod25_no_totient_divisor_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_mod25_no_totient_divisor_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Refutes the original pure-period assertion at modulus 25 for every period dividing the totient.

**Theorem 1.22 (zmod_unit_pow_totient).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.zmod_unit_pow_totient`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.zmod_unit_pow_totient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Euler's theorem for arbitrary units in positive finite residue rings.

**Definition 1.23 (balaMagnitude).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaMagnitude`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaMagnitude` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Natural magnitude of the integral mode base.

**Theorem 1.24 (bala_lambda_magnitude).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_lambda_magnitude`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_lambda_magnitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lambda mode base is the negative of its natural magnitude.

**Theorem 1.25 (mode_prime_power_shift).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.mode_prime_power_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.mode_prime_power_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each unit mode or sufficiently high nonunit mode is periodic under the prime-power totient shift.

**Theorem 1.26 (bala_prime_power_eventual_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_prime_power_eventual_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_prime_power_eventual_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every odd prime power the actual normalized binomial transform is ultimately periodic with period the totient and onset at most the exponent.

**Theorem 1.27 (prime_three_mod_four_magnitude_unit).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.prime_three_mod_four_magnitude_unit`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.prime_three_mod_four_magnitude_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At primes congruent to three modulo four, each mode is a unit by the nonsquare theorem.

**Theorem 1.28 (bala_prime_three_mod_four_pure).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_prime_three_mod_four_pure`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_prime_three_mod_four_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All odd prime powers over primes congruent to three modulo four have pure totient periodicity from index zero.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.alternating_telescoping`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaLambda`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaMagnitude`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaModeSum`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaNumerator`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.balaOddResidue`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_lambda_magnitude`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_mod25_exact_counterexample`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_mod25_no_totient_divisor_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_normalized_odd_modes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_numerator_odd_modes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_odd_residue_modes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_prime_power_eventual_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.bala_prime_three_mod_four_pure`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.binomialConv`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_add_right`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_cosh_even`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_exp_modes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_odd_modes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.conv_odd_modes_cosh`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.expMode`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.mode_prime_power_shift`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.oddAlternatingModes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.odd_modes_even_sum`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.prime_three_mod_four_magnitude_unit`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.secant_signed_step`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.signed_secant_eq_odd_modes`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddModes.zmod_unit_pow_totient`
- Dependency: [D5/S1/Recurrence/Periodic/SecantNumberPurePeriodRefutation](../SecantNumberPurePeriodRefutation.md)
