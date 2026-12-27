# Exact binary pair fibres, parity-one directions, and actual exclusive mass

## Abstract

Pairwise affine parity erasure for literal joint observations

**Theorem 1.1 (Actual singleton-bit channels return precisely the binary pair token).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_readout_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_readout_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Represent each channel's raw sample by its two endpoints, allowing a repeated endpoint for a singleton sample. The protected literal finite readout on a single touched bit returns exactly the common-label singleton if both endpoint bits agree and the empty set otherwise. This equality of concrete readout tokens is independent of any hidden parity assumption.

**Theorem 1.2 (A literal binary pair fibre is closed under affine ternary sum).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For six binary endpoint values, if three pairs have the same common-label or empty token, adding the first two pairs to the third over the two-element field preserves that token. The complete finite binary case space is decided by the kernel proof. The result includes both nonempty singleton fibres and the disagreement fibre.

**Theorem 1.3 (Complete actual linked pairwise readout fibres are affine).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_fibre_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_fibre_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite binary factor and raw-row types, if three raw panels have the same complete linked singleton-bit pair readout, their pointwise field sum has exactly that same complete token. The proof applies the binary local fibre identity to every channel projection at its actual two endpoints. Arbitrary overlaps among channels are allowed.

**Theorem 1.4 (An opposite-parity witness pair forces identical joint token masses).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_fibre_both_parities_equal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_fibre_both_parities_equal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a complete token has a homogeneous even panel witness and a homogeneous odd panel witness, add those witnesses to form a parity-one direction on every raw row. Translation by that direction is an involutive permutation preserving the entire token fibre by affine closure. It interchanges the protected even and odd product weights row by row. Reindexing the actual finite joint-law sum therefore gives equal complete token masses.

**Theorem 1.5 (Every complete actual pairwise token is balanced or exclusive).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_erasure_token`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_erasure_token` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every actual linked token under a finite menu of singleton-bit pair observations, the two opposite parity joint masses are equal, or at least one mass is zero. A nonzero mass entails a homogeneous witness because any row of the wrong parity contributes zero product weight. If both are nonzero, the parity-translation theorem applies. This excludes imbalanced common-support tokens, not merely separately measured marginal differences.

**Theorem 1.6 (Two members of a binary pair fibre have a constant endpoint difference).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When two binary pairs have the same singleton or empty token, their field difference is equal at the two endpoints. If their common token is nonempty, that difference is zero. This is the exact local necessity for an unpinned colored raw-row direction.

**Theorem 1.7 (Constant endpoint directions preserving displayed labels preserve the pair token).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_direction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_direction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a binary direction has the same value at both endpoints and vanishes when the original pair token is nonempty, adding it preserves the token, including empty status. This is the exact local sufficiency, checked on the finite field of two elements.

**Theorem 1.8 (Differences of actual panels sharing a token satisfy every colored-edge direction constraint).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_same_token_free_direction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_same_token_free_direction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any two raw panels with the same complete actual token. Their binary pointwise difference is constant on the endpoints of every single-color observed edge and vanishes there whenever that channel is nonempty. The proof uses the actual readout normalization and the local pair difference theorem.

**Theorem 1.9 (Every allowed colored-edge direction preserves the entire actual token).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_free_direction_preserves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_free_direction_preserves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A direction satisfying equality at each observed bit's two raw endpoints and zero value for each nonempty label preserves the complete actual linked token when added to a raw witness. This includes all empty labels and arbitrary overlapping sample sets. No assumption of independent channel observations is made.

**Theorem 1.10 (Opposite hidden parity is feasible exactly when a parity-one free direction exists).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_opposite_witness_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_opposite_witness_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a feasible homogeneous parity-e raw panel for a complete actual token, an opposite parity witness exists in the same token fibre if and only if a binary direction has row parity one everywhere, is constant on each observed colored edge and vanishes wherever a label is supplied. Necessity subtracts the two parity witnesses; sufficiency adds the free direction to the first. This is the exact native linear-direction criterion underlying the written unpinned-component incidence-span test. No component rank count is assumed here.

**Theorem 1.11 (Full actual joint total variation equals the exclusive mass).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_tv_exclusive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_tv_exclusive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With at least one binary factor, both protected parity laws are normalized, and their independent raw-panel product weights induce normalized complete actual joint laws. The half-sum of absolute mass differences over all complete finite output tuples equals the even-law mass on tokens whose odd-law mass is zero. Pointwise balanced-or-exclusive structure gives this identity: equal-support masses cancel, and total normalization forces both exclusive masses equal. The theorem computes the literal TV as exclusive support mass, not a bound.

**Theorem 1.12 (Arbitrary nonempty sample sets of raw arity at most two satisfy the same actual erasure criterion).**

Lean statement: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_nonempty_arity_two_erasure_token`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_nonempty_arity_two_erasure_token` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each finite-menu channel, suppose its raw sample set is nonempty and has cardinality at most two. Cardinality one gives a repeated endpoint and cardinality two gives its two endpoints. Choosing these endpoint representations reduces the exact original protected joint law to the proven pairwise law, for arbitrary singleton touched binary factors. Every actual complete token again has equal opposite-parity masses or one mass zero.

The written extension in Section 7 of OVERLAPPING_PARITY_RELIABILITY_GRAPH_POLYNOMIAL develops the equivalent unpinned-component matrix span and dual odd-row test, graph rank and Mobius probability formula, and two-bit colored-graph proper-coloring count for exact polynomial-time TV at raw arity two. This native module proves actual affine fibres, parity-one direction equivalence, and exclusive-mass TV; it does not prove the full component rank, graph coloring complexity formula, stochastic Blackwell simulation kernels, or a complexity-class separation.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_nonempty_arity_two_erasure_token`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_erasure_token`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_opposite_witness_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.actual_pairwise_tv_exclusive`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_fibre_affine`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_fibre_both_parities_equal`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_free_direction_preserves`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_readout_value`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_same_token_free_direction`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_affine`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_difference`
- Truth anchor: `D5/S3/Combinatorics/Probability/PairwiseParityErasure.pair_value_direction`
- Dependency: [D5/S3/Combinatorics/Probability/SynchronousParityErasure](SynchronousParityErasure.md)
