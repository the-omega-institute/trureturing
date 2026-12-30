# Exact determinant-cap obstruction and adjacent Farey grid equivalence

## Abstract

CategoricalFareyExactCapWitness

The literal two-row three-column quotient of a primitive circuit gives a strict real positive unit-box target and an exact-cap obstruction whenever a bounded coprime denomination test fails. The finite interval condition is attached directly to integer determinant-one adjacent Farey intervals by Bezout, mediant descent and integer grid coefficients. This supplier proves necessity for universal original matrix boxes even at exact determinant cap; the positive-box sufficiency theorem is separate. A categorical carrier attachment is not asserted here.

**Theorem 1.1 (Actual intrinsic quotient surjectivity).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Bezout combination supplies an integral preimage of every two-coordinate target for the displayed three-column integer matrix.

**Theorem 1.2 (Exact full-minor determinant cap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_exact_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_exact_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every selected pair of columns, including repeated columns, has determinant absolute value at most B, and the first two original columns attain B.

**Theorem 1.3 (Exact primitive integral kernel line).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Bezout integer readout produces the coefficient of the literal kernel vector (q,e,B), so no nonintegral kernel coefficient can occur.

**Theorem 1.4 (Literal kernel vector annihilation).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_annihilates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_annihilates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original integer matrix annihilates the stated vector by the same exact Bezout relation.

**Theorem 1.5 (Strict real unit box and missing integral scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_positive_box_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_positive_box_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real point strictly between determinant-one rational endpoints, chosen nonintegral on the last coordinate, yields a strict positive actual preimage of a signed integral target. Every scaled integer box solution is an integral kernel translate and would supply the forbidden nonnegative coin representation.

**Theorem 1.6 (Exact-cap universality forces pair tests).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyPairScale_of_exact_cap_universal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyPairScale_of_exact_cap_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A failed bounded coprime coin pair produces the intrinsic two-row, three-column witness with exact determinant cap, contradicting universal feasibility at that scale.

**Theorem 1.7 (Universal feasibility implies exact-cap feasibility).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.exact_cap_of_universal_positive_box`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.exact_cap_of_universal_positive_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict universal intrinsic matrix feasibility to the subclass attaining the nominated determinant cap.

**Theorem 1.8 (Mediant descent from adjacent coin tests).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_of_adjacent_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_of_adjacent_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replace a nonadjacent coprime denominator pair by one with its mediant denominator. The denominator-sum deficit decreases, and the returned coin representation expands to an original nonnegative representation.

**Theorem 1.9 (Equivalent adjacent denominator tests).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_iff_adjacent_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_iff_adjacent_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bounded coprime pair condition is equivalent to testing exactly those pairs whose denominator sum exceeds the cap.

**Theorem 1.10 (Integer grid numerator from actual coins).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_adjacent_interval_of_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_adjacent_interval_of_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A determinant-one pair has coprime denominations. Its nonnegative coin representation gives the integral numerator in the literal closed rational interval.

**Theorem 1.11 (Coin representation from a closed adjacent interval grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_adjacent_pair_of_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_adjacent_pair_of_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Bezout and an integer translation construct a determinant-one adjacent interval inside the unit segment. The integral grid numerator yields two nonnegative integral ray coefficients, hence the pair coin representation.

**Theorem 1.12 (Exact Farey interval arithmetic equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_iff_adjacent_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_iff_adjacent_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Farey pair condition is equivalent to the integral grid condition on determinant-one bounded-denominator intervals whose endpoint denominator sum exceeds the cap.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.exact_cap_of_universal_positive_box`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyPairScale_of_exact_cap_universal`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_annihilates`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_exact_minor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_kernel`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_positive_box_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.fareyWitness_surjective`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_adjacent_interval_of_pair`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_adjacent_pair_of_interval`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_iff_adjacent_interval`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_iff_adjacent_pair`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness.farey_pair_of_adjacent_pair`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor](CategoricalFareyTerminalConductor.md)
