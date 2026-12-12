# The exact threshold for the five-vertex fork

## Abstract

Exact fork hosts have at most eight vertices by a checked SAT refutation.

**Definition 1.1 (A nine-vertex exact host).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The existence claim ranges over all simple graphs on nine labeled vertices.

**Theorem 1.2 (Exclusion at order nine).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 36 variables describe the unordered edges on nine vertices. Each clause in the 2,682-clause core forbids a labeled fork with an additional edge in the host or a labeled complement of the fork with an additional edge in the complementary host. In the latter case reversing inclusion by complementation gives a strict subgraph of the fork. The graph valuation satisfies every clause of the core under exactness. Mathlib's LRAT interface proves the empty clause in Lean.

**Theorem 1.3 (Exclusion above order eight).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.card_le_eight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.card_le_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite host of order at least nine has an induced restriction on nine vertices, which would inherit exactness.

**Theorem 1.4 (Exact value eight).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.exact_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.exact_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two disjoint four-cliques attain the upper bound. This settles the five-vertex fork case of Caro, Tuza and Zarb's Open Problem 1. The general tree question remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.card_le_eight`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.exact_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/Threshold.result`
- Dependency: [D5/S0/Certificates/LRATUnsatisfiable](../../../../S0/Certificates/LRATUnsatisfiable.md)
- Dependency: [D5/S3/Combinatorics/Graph/ForkExactness/ExactHost](ExactHost.md)
