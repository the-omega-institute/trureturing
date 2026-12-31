# Alekseyev et al. Conjecture 2 and generalized weighted Franel valuations

## Abstract

Exact ternary valuation of the literal weighted Franel polynomial.

We formalize the z=2 theorem previously proved by Valentio Iverson, arXiv 2603.11069v1 (10 March 2026), Theorem 1, answering Alekseyev et al. arXiv 2505.08935v1 Conjecture 2. Iverson uses MacMahon's identity and unique valuation dominance. Our broader integral-weight extension and native formalization are the contribution; no global first-solve claim is made. Triple Vandermonde establishes the complete gamma expansion, Legendre factorial arithmetic controls ternary valuations, and a unique leading summand prevents cancellation. The signed integer extension includes every weight congruent to minus one modulo three other than minus one itself; the exceptional weight has the separate Dixon identities. The actual full native module passed pinned Lean 4.35 with standard axioms only.

**Theorem 1.1 (vand_shifted).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.vand_shifted`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.vand_shifted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Vandermonde convolution with a shifted lower index and a zero-extended finite range.

**Theorem 1.2 (choose_four).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.choose_four`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.choose_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient binomial with index j expands into an exact two-factor finite convolution.

**Theorem 1.3 (inner_shift).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.inner_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.inner_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exchange of the two nested index sums gives a closed shifted convolution when both supports contain the index.

**Theorem 1.4 (inner_zero).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.inner_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.inner_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the exchanged index exceeds either support, every term vanishes.

**Theorem 1.5 (triple_choose).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.triple_choose`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.triple_choose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three elementary Vandermonde convolutions establish the exact binomial-square identity for arbitrary k and l.

**Definition 1.6 (gamma).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma`

*Formalization.* `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integral gamma coefficient as a product of three natural binomial coefficients.

**Theorem 1.7 (gamma_coeff).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_coeff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coefficient equality for an individual gamma term, including zero-support cases.

**Theorem 1.8 (gamma_coeff_sum).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_coeff_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_coeff_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite sum of gamma coefficients reproduces the actual cubed binomial coefficient.

**Definition 1.9 (weightedPoly).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly`

*Formalization.* `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal weighted Franel polynomial over the integers.

**Definition 1.10 (gammaPoly).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaPoly`

*Formalization.* `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaPoly` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact candidate gamma expansion over the integers.

**Theorem 1.11 (weightedPoly_coeff).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly_coeff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every coefficient of the literal weighted Franel polynomial equals the cubed binomial coefficient.

**Theorem 1.12 (gammaPoly_coeff).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaPoly_coeff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaPoly_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coefficient formula in the gamma basis, including indices outside each monomial support.

**Theorem 1.13 (weightedPoly_eq_gammaPoly).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly_eq_gammaPoly`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly_eq_gammaPoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full polynomial identity, proved by coefficient extensionality and the elementary convolution.

**Definition 1.14 (weighted).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted`

*Formalization.* `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal sum of integer-weighted cubed binomial coefficients with no surrogate recurrence.

**Theorem 1.15 (weighted_eq_gamma).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_eq_gamma`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_eq_gamma` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate the actual weighted polynomial to obtain the exact gamma expansion for every signed integer weight.

**Definition 1.16 (s3).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3`

*Formalization.* `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum of the canonical ternary digits, using the Mathlib natural-digit representation.

**Theorem 1.17 (s3_le).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_le`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Canonical ternary digit sum does not exceed its integer.

**Theorem 1.18 (factorial_val).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.factorial_val`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.factorial_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact Legendre factorial valuation identity without truncated subtraction.

**Theorem 1.19 (choose_val).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.choose_val`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.choose_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact binomial valuation identity as a natural integer equality.

**Theorem 1.20 (s3_add_le).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_add_le`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_add_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Digit-sum subadditivity follows from nonnegative binomial valuation.

**Theorem 1.21 (s3_shift).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Appending any ternary digit to a shifted integer adds exactly that digit to the digit sum.

**Theorem 1.22 (gamma_ne_zero).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every in-range gamma coefficient is nonzero.

**Theorem 1.23 (gamma_val).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact valuation formula for the three binomial factors composing gamma.

**Theorem 1.24 (gamma_val_lower).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val_lower`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The gamma coefficient valuation is at least the ternary digit sum of its index.

**Theorem 1.25 (s3_small).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_small`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_small` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single ternary digit equals its own digit sum.

**Theorem 1.26 (gamma_val_leading).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val_leading`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The leading gamma coefficient at the midpoint has exact ternary valuation equal to the midpoint digit sum.

**Theorem 1.27 (int_val_pow).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.int_val_pow`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.int_val_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact p-adic valuation of powers of a signed integer for the prime three.

**Definition 1.28 (gammaTerm).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm`

*Formalization.* `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One literal evaluated summand in the gamma expansion.

**Theorem 1.29 (gammaTerm_ne_zero).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every in-range gamma term is nonzero away from weights zero and minus one.

**Theorem 1.30 (gammaTerm_val).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_val`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact valuation of a gamma term as sum of its three factor valuations.

**Theorem 1.31 (gammaTerm_leading).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_leading`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The midpoint term has precisely the predicted valuation under the unit-weight condition.

**Theorem 1.32 (gammaTerm_strict).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_strict`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every earlier term has valuation strictly above the midpoint term when three divides the shifted weight.

**Theorem 1.33 (weighted_val_split).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_val_split`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_val_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unique-leading-summand divisibility proves nonvanishing and exact valuation for the literal weighted sum.

**Theorem 1.34 (weighted_val_general).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_val_general`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_val_general` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every signed integer z congruent to minus one modulo three, except z equal to minus one, exact valuation equals ternary midpoint digit sum plus parity times the shifted-weight valuation.

**Theorem 1.35 (weighted_two_val).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_two_val`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_two_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Specializing the general result at z equals two gives the unified source formula for all nonnegative indices.

**Theorem 1.36 (s3_succ_no_carry).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_succ_no_carry`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_succ_no_carry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Incrementing a natural whose last ternary digit is not two raises its digit sum by exactly one.

**Theorem 1.37 (alekseyev_conjecture_two).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.alekseyev_conjecture_two`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.alekseyev_conjecture_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Formalized recovery of the literal Conjecture 2 of Alekseyev, Amdeberhan, Shallit and Vukusic, arXiv 2505.08935v1, previously proved by Valentio Iverson, arXiv 2603.11069v1, Theorem 1, including the specified residue-class branch and n equal to zero.

**Theorem 1.38 (gamma_factorial_identity).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_factorial_identity`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_factorial_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact factorial identity for the actual integral gamma coefficient, with no division hypothesis.

**Theorem 1.39 (weighted_minus_one_even).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_minus_one_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_minus_one_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the exceptional weight minus one the even-indexed polynomial leaves exactly its midpoint gamma term.

**Theorem 1.40 (weighted_minus_one_odd).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_minus_one_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_minus_one_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At weight minus one every odd-indexed weighted polynomial vanishes.

**Theorem 1.41 (dixon_factorial_identity).**

Lean statement: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.dixon_factorial_identity`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.dixon_factorial_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The classical even-index Dixon factorial identity follows from the same exact polynomial expansion.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.alekseyev_conjecture_two`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.choose_four`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.choose_val`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.dixon_factorial_identity`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.factorial_val`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaPoly`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaPoly_coeff`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_leading`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_ne_zero`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_strict`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gammaTerm_val`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_coeff`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_coeff_sum`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_factorial_identity`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_ne_zero`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val_leading`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.gamma_val_lower`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.inner_shift`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.inner_zero`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.int_val_pow`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_add_le`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_le`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_shift`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_small`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.s3_succ_no_carry`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.triple_choose`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.vand_shifted`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly_coeff`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weightedPoly_eq_gammaPoly`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_eq_gamma`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_minus_one_even`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_minus_one_odd`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_two_val`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_val_general`
- Truth anchor: `D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation.weighted_val_split`
