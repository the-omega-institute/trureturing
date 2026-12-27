# Exact finite overlap failure and joint total variation

## Abstract

Graph-anchor parity observations and independent-set counts

**Theorem 1.1 (The actual anchor observation is its first-bit singleton).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_anchor_token`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_anchor_token` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite vertex type, finite edge-pair family and arbitrary raw binary panel, the anchor channel uses only the distinguished raw row and reads its first coordinate. The protected SynchronousParityErasure literal readout therefore returns precisely the singleton containing that coordinate, without requiring a parity assumption.

**Theorem 1.2 (Each actual edge observation detects two anchor agreements).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_edge_token`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_edge_token` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a hidden bit e and suppose every raw two-bit row has parity e. The edge channel reads the second bit of the anchor and both endpoint rows. Since under common parity equality of second bits is equivalent to equality of first bits, its actual literal intersection token equals the anchor second-bit singleton exactly when both endpoints belong to the selected set of vertices agreeing with the anchor first bit. Otherwise it is empty. Thus the graph family uses at most three rows per channel and only a singleton bit projection.

**Theorem 1.3 (Failure of all actual edge observations is exactly independent selection).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failure_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any homogeneous parity raw panel, failure means that every edge token is empty. By the literal edge-token equivalence, this happens if and only if no pair in the supplied finite edge family has both endpoints selected. The resulting finite-set predicate is the usual independent-set predicate when the pair family represents a simple undirected graph.

**Theorem 1.4 (The homogeneous raw failure fibre has twice the independent-set cardinality).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failure_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failure_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact fibre bijection sends a homogeneous parity failure panel to the pair of its anchor first bit and the independent set of vertices agreeing with that bit. Given this pair, every vertex first bit is determined by membership or nonmembership and every second bit by the prescribed parity. The two maps are inverse. Therefore for either value of the hidden parity the number of homogeneous failure panels is exactly two times the number of independent vertex subsets, with no assumed enumeration or asymptotic estimate.

**Theorem 1.5 (Actual failure probability equals the normalized independent-set count).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.actual_graph_failure_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.actual_graph_failure_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Select the protected even or odd law by the hidden parity and form the actual joint finite output law with the graph sample sets. Summing over every token with all edge outputs empty gives the independent-set cardinality multiplied by one half to the power of the vertex cardinality. The theorem swaps the actual output and panel sums, uses the exact protected product weights of homogeneous panels (zero otherwise), and applies the fibre bijection; it is not merely a probability assigned to a separate combinatorial model.

**Theorem 1.6 (Each failed complete token has identical parity masses).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failed_token_joint_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failed_token_joint_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complete graph observation tuple with all edge tokens empty, its mass under the actual even law equals its mass under the actual odd law. The common second-bit flip in every raw row is a permutation that preserves the anchor first bit and all edge nonagreement statuses, while it interchanges the protected parity product weights. Reindexing the full finite fibre sum proves equality.

**Theorem 1.7 (A successful complete graph token is parity exclusive).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_success_exclusive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_success_exclusive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If not all edge tokens are empty, at least one successful edge provides the second bit of the anchor while its first bit is always supplied by the anchor token. Two homogeneous panels of opposite parity cannot share such a complete token. Nonnegativity and the literal finite product-weight law imply that at least one of its two parity masses is zero, including unattainable tokens for which both are zero.

**Theorem 1.8 (Exact actual graph-observation total variation via the independence polynomial).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphParityReadout.actual_graph_total_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphParityReadout.actual_graph_total_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The half-sum of absolute differences of the protected even and odd complete graph-output masses, over every finite output tuple, is one minus the independent-set cardinality multiplied by one half to the power of the vertex cardinality. The proof uses exact normalization of each joint law, pointwise failed-token mass equality, pointwise success exclusivity, and the exact independent-set failure probability in each parity. This proves the literal observation counting identity at arbitrary finite graph size.

In the written source OVERLAPPING_PARITY_RELIABILITY_GRAPH_POLYNOMIAL, Theorem 5.1 interprets this as one minus the independence polynomial at one divided by two to the number of vertices, and uses the known independent-set counting complexity. This module formalizes the exact graph counting realization and total variation, not the computational-complexity reduction, explicit stochastic Blackwell equivalence, weighted vertex-bundle extensions, or arbitrary-menu syndrome spectrum.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.actual_graph_failure_probability`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.actual_graph_total_variation`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_anchor_token`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_edge_token`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failed_token_joint_eq`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failure_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_failure_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphParityReadout.graph_success_exclusive`
- Dependency: [D5/S3/Combinatorics/Probability/SynchronousParityErasure](SynchronousParityErasure.md)
