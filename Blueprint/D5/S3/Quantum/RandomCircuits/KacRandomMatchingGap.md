# Conditional Loewner-order bound for random-matching averaging and block clipping

## Abstract

Under conditional Alon-Puder Loewner bounds on commuting orthogonal projections, random-matching averaging satisfies the Loewner bound N_S <= (3/4 - 1 / (d (d - 1)^2)) (1 - P_S) + P_S for every positive even size d = |S|.

For any finite-dimensional complex matrix algebra and any finite ground set S equipped with orthogonal projections P_B (B subseteq S) commuting on disjoint subsets, the random-matching averaging operator N_S equals 1 when |S| < 2 and satisfies the recursion N_S = (1 / C(|S|, 2)) sum_{|e| = 2} P_e N_{S \ e} whenever |S| >= 2.

Assuming the Alon-Puder k-subset Loewner bounds with g_k(d) = (d + 1) k (k - 1) / ((k + 1) d (d - 1)) at k = 2 and k = |T| - 2 for every finite even set T with |T| >= 4, a Loewner-order induction establishes N_S <= (3/4 - 1 / (d (d - 1)^2)) (1 - P_S) + P_S for every even d = |S| >= 2.

**Definition 1.1 (Alon-Puder hypergraph spectral gap function).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.alonPuderGap`

*Formalization.* `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.alonPuderGap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural numbers k and n, alonPuderGap k n equals (n + 1) k (k - 1) / ((k + 1) n (n - 1)), evaluating to 0 at n = 0 or n = 1 by real division by zero.

**Definition 1.2 (Uniform k-subset projection average).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.subsetAvg`

*Formalization.* `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.subsetAvg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a projection family P indexed by finite subsets of a ground type, subsetAvg P k S is the uniform average of P B over all k-element subsets B of S (and equals 0 when k > |S|).

**Definition 1.3 (Random-matching averaging operator).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.matchingAvg`

*Formalization.* `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.matchingAvg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Defined recursively by matchingAvg P S = 1 when |S| < 2, and the uniform average of P e * matchingAvg P (S \ e) over all 2-element subsets e of S when |S| >= 2.

**Theorem 1.4 (Exact rational induction identity for the matching gap).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.alonPuder_matching_gap_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.alonPuder_matching_gap_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer d >= 2, (3/4) alonPuderGap 2 d + (1/4) alonPuderGap (d - 2) d = 1/4 + 1 / (d (d - 1)^2).

**Theorem 1.5 (Conditional Loewner-order bound for random-matching averaging).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.random_matching_uniform_spectral_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.random_matching_uniform_spectral_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Whenever orthogonal projections P_B commute on disjoint subsets and satisfy the Alon-Puder Loewner bound at k = 2 and k = |T| - 2 on all finite even sets T with |T| >= 4, matchingAvg P S is bounded in the Loewner order by (3/4 - 1 / (|S| (|S| - 1)^2)) (1 - P_S) + P_S for every even S with |S| >= 2.

**Definition 1.6 (Subnormalized block clipping weight).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.clipWeight`

*Formalization.* `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.clipWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real block trace p and threshold cap, clipWeight p cap equals 1 when p <= 0 and min(1, cap / p) when p > 0.

**Definition 1.7 (Subnormalized clipped matrix block).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.clippedBlock`

*Formalization.* `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.clippedBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Scales a square complex matrix sigma by clipWeight (Re Tr sigma) cap; for positive semidefinite sigma and cap >= 0, this preserves positivity and caps the real trace at cap.

**Theorem 1.8 (Fiber excess transfer from marginal weights).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.fiber_excess_le_marginal_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.fiber_excess_le_marginal_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonnegative joint weights r on A x W, any threshold c >= 0, and any map f : A x W -> Gamma whose restriction to each second-coordinate slice w is injective (equivalently, each fiber injects into W via the second coordinate), the total excess above |W| c summed over fibers is at most the marginal excess above c summed over A.

**Theorem 1.9 (Subnormalized occupation-block clipping and Hilbert-Schmidt bound).**

Lean statement: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.subnormalized_block_clipping`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.subnormalized_block_clipping` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any threshold cap >= 0, clipping every positive semidefinite block of a unit-trace block-diagonal matrix to trace at most cap preserves positivity and operator domination, removes exact trace mass sum_a max(Re Tr(sigma_a) - cap, 0), and bounds the sum of squared Hilbert-Schmidt norms sum_a Re Tr(tau_a^2) by cap.

## References

- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.alonPuderGap`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.alonPuder_matching_gap_identity`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.clipWeight`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.clippedBlock`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.fiber_excess_le_marginal_excess`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.matchingAvg`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.random_matching_uniform_spectral_gap`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.subnormalized_block_clipping`
- Truth anchor: `D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.subsetAvg`
