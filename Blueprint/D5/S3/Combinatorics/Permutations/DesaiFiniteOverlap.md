# Finite overlap estimates for two uniform subsets

## Abstract

The overlap law, split-pair involution, and finite estimates for uniform subsets.

**Theorem 1.1 (The overlap law).**

Lean statement: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.sampleMean_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.sampleMean_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed first support and a uniformly sampled second support, partition the sample by its intersection size. Choosing the intersection and the remaining elements gives the two binomial factors in the probability mass.

**Theorem 1.2 (Binomial moments of the overlap).**

Lean statement: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.overlap_binomial_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.overlap_binomial_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count each subset of the intersection of the given size once by summing over the possible prescribed members of the second support. The first and second moments follow by taking the prescribed sizes one and two.

**Theorem 1.3 (Parity cancels on samples that split a pair).**

Lean statement: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.abs_parityKernel_le_residualMass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.abs_parityKernel_le_residualMass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first split pair has one selected endpoint. Exchanging the endpoints preserves the first split index and reverses overlap parity, so the signed sum reduces to samples with no split.

**Theorem 1.4 (The second moment of the split count).**

Lean statement: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.split_count_second_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.split_count_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count one split and two distinct splits by specifying the selected and excluded endpoints. Summing over pairs gives the second moment used in the parity bound.

**Theorem 1.5 (An exponential moment of misses).**

Lean statement: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.miss_exponential_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.miss_exponential_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n is at most twice k, the probability of missing any prescribed set is at most one half raised to its cardinality. Expanding the exponential moment by subsets of missed positions gives the bound (3/2) to the power k.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.abs_parityKernel_le_residualMass`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.miss_exponential_moment`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.overlap_binomial_moment`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.sampleMean_overlap`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap.split_count_second_moment`
