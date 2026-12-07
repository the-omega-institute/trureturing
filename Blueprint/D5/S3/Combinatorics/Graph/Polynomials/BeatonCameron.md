# The Beaton–Cameron independence order

## Abstract

For every connected finite triangle-free simple graph G, let P be the path on the same number of vertices and K the balanced complete bipartite graph. The evaluation of P is at least that of G from the greatest real root of G through zero. The evaluation of G is at least that of K from the greatest real root of K through zero. Both intervals include their endpoints.

**Theorem 1.1 (The Beaton–Cameron independence order).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron` (`✓ std3`). ∎

*Resolves.* `Problems/beaton-cameron-2022-triangle-free-independence-order` (proved) by `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"beaton-cameron-2022-triangle-free-independence-order","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Iain Beaton and Ben Cameron (2022). *On the largest real root of the independence polynomial of a unicyclic graph*. DOI: [10.30538/psrp-odam2022.0077](https://doi.org/10.30538/psrp-odam2022.0077). URL: <https://arxiv.org/abs/2006.05511v2>.

*Commentary.*

For every connected finite triangle-free simple graph G, let P be the path on the same number of vertices and K the balanced complete bipartite graph. The evaluation of P is at least that of G from the greatest real root of G through zero. The evaluation of G is at least that of K from the greatest real root of K through zero. Both intervals include their endpoints.

The lower comparison composes the rooted terminal-leaf move to a path with the spanning-tree comparison. The upper comparison combines induced deletion, twin-class symmetrization and bipartition balancing.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper](BeatonCameronUpper.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound](IndependencePolynomialPathBound.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/MixedPowerExtrema](../../SpectralGraph/MixedPowerExtrema.md)
