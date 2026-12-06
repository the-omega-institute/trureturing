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

Let n be the population size, k the sample size, and B the fixed support. For k ≤ n, take the original degree to be the size of B and the degree increment to be the size of its complement. Writing the antidiagonal index as (j, k − j) identifies the degree-elevation average with the fixed-support overlap law. The frozen OccilBernsteinDegreeElevation.choose_moment then evaluates the binomial moment at every order r. For r ≤ n, dividing by choose(n,r) gives the ratio of falling factorials after canceling the common factor r!. For r > n, both sides vanish. Orders one and two give the mean and, using x² = x + 2 choose(x,2), the second moment.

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
- Dependency: [D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation](../../Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.md)
