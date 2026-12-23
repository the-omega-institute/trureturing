# The balanced bipartite bound on its full root interval

## Abstract

On every nonempty finite carrier, the balanced complete bipartite graph has a greatest real independence root in [−1, 0). Its evaluation is at most that of every triangle-free graph on that carrier throughout the interval from that root to zero.

**Theorem 1.1 (The balanced bipartite bound on its full root interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper.beaton55_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper.beaton55_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On every nonempty finite carrier, the balanced complete bipartite graph has a greatest real independence root in [−1, 0). Its evaluation is at most that of every triangle-free graph on that carrier throughout the interval from that root to zero.

Twin-class copying weakly lowers the evaluation and decreases the number of neighborhood classes. The terminal multipartite graph has at most two parts, and balancing those parts lowers the evaluation further. A maximizing root witness identifies the interval endpoint. The resulting comparison supplies the upper branch of beaton_cameron.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper.beaton55_upper`
- Dependency: [D5/S3/Combinatorics/Graph/LinearForests/FiniteForestCatalan](../LinearForests/FiniteForestCatalan.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots](IndependencePolynomialRoots.md)
- Dependency: [D5/S3/StatisticalMechanics/HardCore/IndependentPartitionDeletion](../../../StatisticalMechanics/HardCore/IndependentPartitionDeletion.md)
