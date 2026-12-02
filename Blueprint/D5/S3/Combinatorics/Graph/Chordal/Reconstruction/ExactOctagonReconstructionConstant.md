# Exact chordal reconstruction in the regular octagon

## Abstract

The regular octagon has exact chordal reconstruction coefficient (1 + √2)/2. Every fixed finite chordal graph has a smaller coefficient.

**Theorem 1.1 (Universal residual bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_le_lambda`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_le_lambda` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply scalar chordal reconstruction to each of the four unsigned facet evaluations. Synthesize the four potentials with half the sum of the corresponding normal vectors. The frame identity recovers the original edge gain, and each facet of the synthesized residual is bounded by half the absolute row sum, (1 + √2)/2.

**Theorem 1.2 (Finite witnesses below the constant).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_gt_sub_eps`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_gt_sub_eps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The old vertices are the leaves of a full binary tree and form a clique. A fresh vertex sees its parent and old descendants. Reverse insertion gives the elimination order.

Use the lexicographic first split to assign old gains. For each triangle whose gains do not cancel, at most three bits determine the local row. Above height three the rows are affine in a power of 1 − √2. Checking the endpoints at heights four and five bounds all subsequent rows.

Split the incoming normal at every fresh vertex into the normals turned by 90 and −45 degrees, with weights one and √2. Every carrying edge except the root input has pairing equal to (1 + √2)/2 times its mass. The total mass grows geometrically and the root deficit stays bounded.

Copy the template on every coordinate line of one word clique. Averaging the line pairings leaves a term from the old divergences. Subtract one fixed core potential before pairing, since the old divergences sum to zero. The core edge cap bounds those potential differences by the candidate residual cap plus one. The centered word moment estimate then bounds the remaining term by that factor times the flow mass times the square root of ((Q − 1)/L), where Q is the old clique size and L is the word length. The correction tends to zero as the word length grows.

**Theorem 1.3 (Exact universal coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_sup_eq_lambda`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_sup_eq_lambda` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient is the supremum of zero and the strict finite obstruction thresholds. The universal potential bound bounds every threshold above, and the finite witnesses approach the same value from below.

**Theorem 1.4 (Quantitative pinned flow gap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_pinned_flow_ratio_le_sub_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_pinned_flow_ratio_le_sub_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Decompose each edge functional into signed normals with total mass equal to its dual norm. Rescale the diagonal normals to integer vectors and write A and D for the axial and diagonal coefficient sums. Two square residual bounds give a pairing deficit of at least (√2 − 1)|A − √2 D|/2.

A nonnegative balanced kernel vector decomposes into vectors of minimal support. Each such vector has an integer representative from maximal minors, and Hadamard bounds the minors. The nonzero integer A² − 2D² then bounds the deficit relative to mass by (√2 − 1)/(4K² 4^(K−1)) for K = 2F + 1, where F counts the fresh vertices.

**Theorem 1.5 (Strict finite-graph bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_finite_chordal_strict_lt_lambda`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_finite_chordal_strict_lt_lambda` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite-dimensional separation yields one potential for each gain, with a residual cap below (1 + √2)/2 by an explicit positive amount depending only on the number of vertices. The same cap applies to every unit-curl skew gain on the graph.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_gt_sub_eps`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_le_lambda`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_chordal_reconstruction_sup_eq_lambda`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_finite_chordal_strict_lt_lambda`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant.octagon_pinned_flow_ratio_le_sub_gap`
