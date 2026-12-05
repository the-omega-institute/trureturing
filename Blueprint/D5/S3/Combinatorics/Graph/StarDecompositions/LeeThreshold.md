# The sharp threshold in Lee’s Question 6(i)

## Abstract

The sharp threshold in Lee’s Question 6(i).

**Definition 1.1 (Exact scope of Question 6(i)).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.LeeQuestion6i`

*Formalization.* `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.LeeQuestion6i` (`✓ std3`).

*Citation.* Juho Lee (2026). *Star decomposition of complete multipartite graphs*. DOI: [10.48550/arXiv.2611.24973](https://doi.org/10.48550/arXiv.2611.24973). URL: <https://arxiv.org/abs/2611.24973v1>.

*Commentary.*

For every finite simple complete multipartite graph G and every integer k at least four, if d(u)+d(v) is at least k squared for every edge uv, then the edges of G partition into stars with k or k+1 leaves. Edgeless graphs satisfy the edge condition and have the empty decomposition.

**Theorem 1.2 (The threshold k squared suffices).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.leeQuestion6i`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.leeQuestion6i` (`✓ std3`). ∎

*Resolves.* `Problems/lee-2026-multipartite-star-decomposition` (proved) by `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.leeQuestion6i`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lee-2026-multipartite-star-decomposition","declaration_gid":"D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.leeQuestion6i","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Juho Lee (2026). *Star decomposition of complete multipartite graphs*. DOI: [10.48550/arXiv.2611.24973](https://doi.org/10.48550/arXiv.2611.24973). URL: <https://arxiv.org/abs/2611.24973v1>.

*Commentary.*

The proof uses strong induction on the order. The edgeless and bipartite cases have direct decompositions. For graphs with at least three parts, the large-part construction precedes the order bound at k equal to four. For k at least five, high minimum degree gives the rounding case. Low minimum degree then leaves either a checked bounded domain at k at most eight or the cyclic construction at k at least nine.

**Theorem 1.3 (Lee’s tripartite sharpness example).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.sharpness_tripartite`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.sharpness_tripartite` (`✓ std3`). ∎

*Citation.* Juho Lee (2026). *Star decomposition of complete multipartite graphs*. DOI: [10.48550/arXiv.2611.24973](https://doi.org/10.48550/arXiv.2611.24973). URL: <https://arxiv.org/abs/2611.24973v1>.

*Commentary.*

For each k at least three, the complete tripartite graph with part sizes k(k-1)-1, k-2 and 1 has every adjacent degree-sum at least k squared minus one, with equality on an edge between the first two parts. In any eligible orientation every edge incident to the largest part must point into that part. To avoid a forbidden score, each vertex of the middle part must point to the singleton. The singleton is then forced to have the same forbidden score k(k-1)-1. This is Proposition 4.6 of Lee’s paper.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.LeeQuestion6i`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.leeQuestion6i`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.sharpness_tripartite`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction](FiniteReduction.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/HighDegree](HighDegree.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/LargePart](LargePart.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/LowDegree](LowDegree.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/Orientations](Orientations.md)
