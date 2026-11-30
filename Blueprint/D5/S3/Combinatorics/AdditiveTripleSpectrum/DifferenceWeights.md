# Ordered differences and the weight histogram

## Abstract

Ordered additive triples are counted by difference weights, whose histogram determines the fixed-cardinality spectrum.

**Definition 1.1 (Ordered difference weight).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.differenceWeight`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.differenceWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set B in an additive group, the weight at a counts the ordered pairs (b, b′) in B × B with b′ − b = a.

**Definition 1.2 (Ordered additive triple count).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.tripleCount`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.tripleCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite sets A and B in an additive group, count the ordered triples (a, b, b′) in A × B × B with a + b = b′. If zero belongs to A, every pair (b, b) contributes at that shift.

**Theorem 1.3 (Triple count as a sum of weights).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.tripleCount_eq_sum_differenceWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.tripleCount_eq_sum_differenceWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite A and B, summing the difference weight of B over the shifts in A gives the triple count. The fibers of the first-coordinate projection are the ordered-pair sets counted by the weights.

**Definition 1.4 (Size of a label fiber).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.fiberCard`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.fiberCard` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set U and a label function, the fiber size at i is the number of elements of U with label i.

**Theorem 1.5 (Subset selection by label counts).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.exists_subset_card_sum_iff_fiberCounts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.exists_subset_card_sum_iff_fiberCounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I contain every label of U and give each label i a natural-number weight w(i). A subset of U of size s and total weight k exists exactly when natural counts c(i) for i in I are bounded by their fiber sizes, sum to s and have weighted sum k. Labels with equal weights keep separate capacities.

**Theorem 1.6 (Spectrum for a fixed B).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.exists_tripleCount_iff_fiberCounts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.exists_tripleCount_iff_fiberCounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite additive group, label every shift by its difference weight for B. A shift set of size s gives k triples exactly when counts from the attained weight classes respect their capacities, sum to s and have weighted sum k. The zero-weight class, when present, is available at its full capacity.

**Definition 1.7 (Polynomial for bounded selections).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each label i in the finite set I, raise 1 + XY^w(i) to the capacity m(i), then multiply the resulting factors. In the natural-number additive monoid algebra on pairs of naturals, the coefficient index (s, k) records the exponents of X and Y in that order.

**Theorem 1.8 (Coefficient counts the eligible subsets).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When I contains every label of U and the capacities are the label fiber sizes in U, the coefficient at (s, k) counts the subsets of U of size s and total weight k. Each element of U supplies its own choice even when several elements have the same label.

**Theorem 1.9 (Positive coefficient and bounded counts).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_pos_iff_fiberCounts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_pos_iff_fiberCounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary natural weights and capacities on I, the coefficient at (s, k) is positive exactly when the chosen counts are bounded by the capacities, sum to s and have weighted sum k.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.differenceWeight`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.exists_subset_card_sum_iff_fiberCounts`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.exists_tripleCount_iff_fiberCounts`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.fiberCard`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.tripleCount`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.tripleCount_eq_sum_differenceWeight`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_eq_card`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.weightPolynomial_coeff_pos_iff_fiberCounts`
