# Dyadic Stirling partition dominance

## Abstract

Exact dyadic block carry constancy and unique signed partition dominance give a uniform bounded-exception theorem.

**Definition 1.1 (weight).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.weight`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum of actual Mathlib binary digits of a natural number.

**Theorem 1.2 (weight block).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.weight_block`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.weight_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c and b below 2^h, the binary digit sum of c·2^h+b is the sum of the digit sums of c and b.

**Theorem 1.3 (factorial valuation).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.factorial_valuation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.factorial_valuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact dyadic Legendre factorial identity, without truncated subtraction.

**Theorem 1.4 (carry).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.carry`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.carry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unsaturated binary carry count for a binomial coefficient, derived from factorial valuations.

**Theorem 1.5 (block carry).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.block_carry`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.block_carry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed c,t,h and every b below 2^h, the actual 2-adic valuation of choose(c·2^h+t·2^h+b,c·2^h) equals the valuation of choose(c+t,c).

**Theorem 1.6 (denominator digit bound).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.denominator_digit_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.denominator_digit_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural i, twice the actual 2-adic valuation of i+2 is at most i+2.

**Definition 1.7 (degree).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.degree`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.degree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of parts, summed over the actual finite vector of multiplicities.

**Definition 1.8 (wt).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.wt`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.wt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The weighted partition size, with index i representing a part of size i+1.

**Definition 1.9 (dval).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact denominator valuation sum over all multiplicities and parts of size i+1.

**Definition 1.10 (leading).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.leading`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.leading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The distinguished partition with N parts of size one and all other multiplicities zero; this also handles N=0.

**Theorem 1.11 (degree le wt).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.degree_le_wt`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.degree_le_wt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of parts is at most the weighted partition size.

**Theorem 1.12 (dval le wt).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_le_wt`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_le_wt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total denominator valuation of a partition is at most its weighted size.

**Theorem 1.13 (dval double bound).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_double_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_double_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Twice the partition denominator valuation is at most its weight plus its number of parts.

**Theorem 1.14 (dval lt of not leading).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_lt_of_not_leading`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_lt_of_not_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among all partitions of weight at most N the distinguished partition is the only one whose denominator valuation can reach N.

**Definition 1.15 (mult Coeff).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.multCoeff`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.multCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sequential positive multinomial coefficient formed by choosing each part multiplicity from the remaining suffix.

**Definition 1.16 (denom).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.denom`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.denom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual rational denominator product of powers of i+2.

**Theorem 1.17 (denom val).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.denom_val`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.denom_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The p-adic valuation of the actual rational denominator equals the explicit denominator valuation sum.

**Definition 1.18 (term).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.term` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The signed rational partition term with binomial factor, exact multinomial and denominator product.

**Theorem 1.19 (term ne zero).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every signed rational partition term is nonzero.

**Theorem 1.20 (term val).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_val`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dyadic valuation of a signed term is its binomial valuation plus multinomial valuation minus its actual denominator valuation.

**Definition 1.21 (block V).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.blockV`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.blockV` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The dyadic valuation of choose(c+t,c) that is constant on a complete lower-bit block.

**Theorem 1.22 (leading term val).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.leading_term_val`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.leading_term_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When N=t·2^h+B with B below 2^h, the distinguished term has exact valuation blockV(c,t)−N.

**Theorem 1.23 (term strict dominance).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_strict_dominance`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_strict_dominance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If B is at least twice blockV(c,t), every other actual partition term is strictly above blockV(c,t)−N, including partitions with fewer parts than the block floor.

**Theorem 1.24 (sum unique val).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.sum_unique_val`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.sum_unique_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite rational sum with a single nonzero term strictly below every other valuation is nonzero and retains that exact least valuation.

**Definition 1.25 (partition Family).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.partitionFamily`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.partitionFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full finite family of count vectors with weighted size at most N, using bounded multiplicities and one harmless extra slot.

**Theorem 1.26 (partition repr).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.partition_repr`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.partition_repr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each natural multiplicity vector of weight at most N has a unique representation in the bounded partition family.

**Definition 1.27 (coeff Sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.coeffSum`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.coeffSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complete sum of signed rational terms over the actual bounded partition family.

**Theorem 1.28 (coeff Sum val).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.coeffSum_val`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.coeffSum_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the guaranteed dyadic block region, the entire finite rational coefficient sum is nonzero with valuation blockV(c,t)−N.

**Definition 1.29 (exception Budget).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.exceptionBudget`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.exceptionBudget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit h-independent sum over t<c of twice the high-block binomial valuation.

**Definition 1.30 (bad Remainders).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.badRemainders`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.badRemainders` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set of N<c·2^h that fail the sufficient low-remainder dominance criterion.

**Theorem 1.31 (bad Remainders card).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.badRemainders_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.badRemainders_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of remainders failing the criterion is at most the exact exception budget, by injective quotient/remainder counting into a finite sigma family.

**Definition 1.32 (stirling Proxy).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingProxy`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingProxy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complete signed partition sum multiplied by the actual rational n!/k! factor. The written formal-residue identity connecting this to Stirling numbers is separate.

**Definition 1.33 (predicted Val).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.predictedVal`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.predictedVal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit integer valuation predicted by Adelberg and Lengyel, using actual binary digit sums and binomial valuation.

**Theorem 1.34 (proxy correct).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxy_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxy_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the low-remainder criterion the entire normalized rational partition expression is nonzero and has exactly the predicted valuation.

**Definition 1.35 (proxy Failures).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxyFailures`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxyFailures` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite set of positive columns in a dyadic row whose normalized signed partition expression vanishes or fails the exact predicted valuation.

**Theorem 1.36 (proxy Failures card).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxyFailures_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxyFailures_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact number of positive columns failing the normalized rational partition valuation is bounded by exceptionBudget(c), uniformly in h, without assuming the formal residue identity.

**Theorem 1.37 (sequential multinomial spec).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.sequential_multinomial_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.sequential_multinomial_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequential multinomial times the actual product of multiplicity factorials equals the factorial of the total number of parts, so the coefficient is the genuine multinomial.

**Definition 1.38 (residue Bridge).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.residueBridge`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.residueBridge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicitly separated proposition equating the normalized finite partition expression to the actual Mathlib Stirling number. Its independent written proof uses formal residue substitution; this definition does not establish it in Lean.

**Theorem 1.39 (stirling correct of bridge).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirling_correct_of_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirling_correct_of_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the explicit formal-residue identity and the low-remainder criterion, the actual Mathlib Stirling number is nonzero and has the exact predicted valuation.

**Definition 1.40 (stirling Failures).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingFailures`

*Formalization.* `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingFailures` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual set of positive Stirling columns whose value is zero or whose dyadic valuation fails the predicted identity.

**Theorem 1.41 (stirling Failures card of bridge).**

Lean statement: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingFailures_card_of_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingFailures_card_of_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conditional native endpoint: if the explicit formal-residue identity holds for the positive columns of the row, the count of actual Stirling valuation failures is at most exceptionBudget(c). The bridge is supplied by the written proof, not asserted in this module.

## References

- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.badRemainders`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.badRemainders_card`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.blockV`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.block_carry`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.carry`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.coeffSum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.coeffSum_val`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.degree`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.degree_le_wt`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.denom`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.denom_val`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.denominator_digit_bound`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_double_bound`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_le_wt`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.dval_lt_of_not_leading`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.exceptionBudget`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.factorial_valuation`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.leading`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.leading_term_val`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.multCoeff`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.partitionFamily`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.partition_repr`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.predictedVal`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxyFailures`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxyFailures_card`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.proxy_correct`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.residueBridge`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.sequential_multinomial_spec`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingFailures`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingFailures_card_of_bridge`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirlingProxy`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.stirling_correct_of_bridge`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.sum_unique_val`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_ne_zero`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_strict_dominance`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.term_val`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.weight`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.weight_block`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingDyadicDominance.wt`
