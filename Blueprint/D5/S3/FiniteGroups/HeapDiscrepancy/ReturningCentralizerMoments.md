# Recovering centralizer sizes from commuting partners

## Abstract

What information is carried by counts with successively more commuting partners?

Fix a finite group and a power n. Choose a point whose nth power is the identity. Each of s labeled partners must commute with this point. The partners are chosen independently and may repeat. If the point has c possible partners, it contributes c to the first count and c squared to the second. At s = 0 each returning point contributes once.

**Theorem 1.1 (Counting by centralizer size).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.starCount_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.starCount_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Group the returning points by their centralizer size. For a list of k distinct candidate sizes covering every returning point, the total is the sum of each bin count times its size to the power s. Extra candidate sizes have empty bins.

**Theorem 1.2 (Recovering the bins from k consecutive counts).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.histogram_eq_of_star_window`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.histogram_eq_of_star_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one list of k distinct candidate sizes covering both finite groups. Suppose their counts agree for s = t through t + k − 1, for a natural number t. Weight each bin difference by its size to the power t. The k equations are a Vandermonde system over the integers. Distinct sizes force the weighted differences to vanish. At a positive size we can cancel its power. A candidate size of zero also has equal bins because every group element commutes with the identity.

**Theorem 1.3 (Predicting every partner count).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.starCount_eq_of_window`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.starCount_eq_of_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Insert the recovered bin equalities in the grouping formula. The counts now agree for every natural number of partners, including those before the observed window. For the cyclic group of order two at n = 1, only the identity returns. Its bin has size two and multiplicity one, giving 1, 2, 4, 8 for zero through three partners.

The window length uses a common covering list. Reconstructing a group up to isomorphism from its bin counts requires additional information about the family.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.histogram_eq_of_star_window`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.starCount_eq_of_window`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments.starCount_eq_sum`
