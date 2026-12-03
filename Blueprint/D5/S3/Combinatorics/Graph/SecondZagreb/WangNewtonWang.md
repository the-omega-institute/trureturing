# Wang–Newton–Wang Conjecture 6.1

## Abstract

Wang–Newton–Wang Conjecture 6.1.

**Definition 1.1 (The eventual uniqueness conjecture).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.ConjectureSixOne`

*Formalization.* `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.ConjectureSixOne` (`✓ std3`).

*Citation.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

For every natural q ≥ 3 there is a threshold N ≥ q + 2 such that for every n ≥ N, the balanced book is connected and has cyclomatic number q. Each connected simple graph of order n and cyclomatic number q has at most the balanced radius, and a tying graph is isomorphic to the balanced book.

**Theorem 1.2 (An explicit threshold for unique maximization).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer` (`✓ std3`). ∎

*Resolves.* `Problems/wang-newton-wang-2026-second-zagreb` (proved) by `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wang-newton-wang-2026-second-zagreb","declaration_gid":"D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

For every natural q and n with q ≥ 3 and n ≥ 10¹⁴(q + 1)², the balanced book has n vertices, is connected, and has cyclomatic number q. Every connected simple graph of order n and cyclomatic number q has second Zagreb spectral radius at most the balanced value. Equality holds if and only if the graph is isomorphic to the balanced book. Taking N = 10¹⁴(q + 1)² gives the existential threshold in Conjecture 6.1.

The determinant comparison uses the polynomial in equation (3.2) and the method of Lemmas 3.1 and 3.2. The strict comparison applies for q ≥ 3 under the bound above.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.ConjectureSixOne`
- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang.balancedHubGraph_unique_maximizer`
- Dependency: [D5/S3/Combinatorics/Graph/SecondZagreb/ExteriorExclusion](ExteriorExclusion.md)
