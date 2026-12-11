# Convexity of induced K₂,₃ copies

## Abstract

Under the medico and induced K₂,₄ exclusion hypotheses, every induced K₂,₃ is closed under ambient shortest-path intervals.

**Theorem 1.1 (Interval closure of an induced K₂,₃).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanConvexK23.convex_range_of_induced_k23`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanConvexK23.convex_range_of_induced_k23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

Let G be a finite connected simple graph with a medico vertex and no induced K₂,₄. For any induced embedding of K₂,₃, write S for its image. For all x and y in S, the shortest-path interval I_G(x,y) is contained in S. A vertex z lies in that interval exactly when $\operatorname{d}\left(x, z\right) + \operatorname{d}\left(z, y\right) = \operatorname{d}\left(x, y\right)$.

Distinct vertices in one part of the copy are at distance two, so an interior vertex of their interval is a common neighbor. The two vertices in the smaller part must lie two layers apart in distance from the medico root. An extra common neighbor of that pair would extend the copy to an induced K₂,₄. For a pair in the larger part, the two vertices in the smaller part already supply the unique common neighbor at each possible rank.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanConvexK23.convex_range_of_induced_k23`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube](MedicoPartialCube.md)
