# The 1-well-covered Roller-Coaster conjecture

## Abstract

A finite 1-well-covered graph realizes any prescribed strict order of the independence polynomial coefficients from the ceiling of two thirds of its independence number through the top degree.

**Theorem 1.1 (Arbitrary orderings of the upper coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result` (`✓ std3`). ∎

*Resolves.* `Problems/levit-mandrescu-2017-one-well-covered-roller-coaster` (proved) by `D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"levit-mandrescu-2017-one-well-covered-roller-coaster","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vadim E. Levit and Eugen Mandrescu (2017). *The Roller-Coaster Conjecture Revisited*. DOI: [10.1007/s00373-017-1834-z](https://doi.org/10.1007/s00373-017-1834-z). URL: <https://arxiv.org/abs/1612.03736v1>.

*Acknowledgement.* Jonathan Cutler and Luke Pebody (2017). *Maximal-clique partitions and the Roller Coaster Conjecture*. DOI: [10.1016/j.jcta.2016.06.019](https://doi.org/10.1016/j.jcta.2016.06.019). URL: <https://arxiv.org/abs/1412.4595v1>.

*Commentary.*

For every positive q and each permutation of the inclusive interval from ceiling(2q/3) to q, a finite graph with at least two vertices has independence number q and realizes the permuted strict coefficient order. The graph and each one-vertex deletion are well-covered and have independence number q. Each vertex of the original graph has a neighbor.

The condition q > 0 is necessary. Every singleton in a simple graph is independent, so a simple graph with at least two vertices has independence number at least one. [Levit–Mandrescu, arXiv:1612.03736v1, p. 2](https://arxiv.org/pdf/1612.03736v1#page=2)

In the Cutler–Pebody compatibility graph, a vertex in part a is a table on the k-element subsets that omit a. Vertices in distinct parts are adjacent when their tables agree on the common inputs. Gluing a clique's entries and extending the resulting table gives a clique on all q parts. For i specified parts the missing inputs are the k-element subsets containing all i parts. Their number is binomial(q−i, k−i) for i at most k and zero for i greater than k. Each assignment on the remaining inputs gives exactly one clique on those parts.

The complements of these blocks are well-covered. Join the required numbers of copies and replace each vertex of the join by a two-vertex clique. Projection preserves the size of every independent set. Every fiber still has a representative after a single deletion, so maximality in the original graph or a deletion is equivalent to maximality of the projection. Each independent i-set in the join has exactly 2^i lifts to the full dilation.

Assign successive integer targets, separated by one, in the required coefficient order. Divide by 2^i times binomial(q,i) before taking successive differences. The resulting rational differences are nonnegative, and clearing denominators and block sizes gives natural copy counts. In the normalized coefficient, the blocks with k below i contribute the target exactly. The remaining blocks contribute less than one quarter, so all strict comparisons hold. A singleton interval has no strict comparisons and retains the same graph existence requirement.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result`
- Dependency: [D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct](../WellCoveredPowerCliqueProduct.md)
