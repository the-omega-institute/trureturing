# Fast queries into a fixed comparability-graph aggregator

## Abstract

One fixed Section 6 aggregator for a comparability graph admits deterministic clique queries in O(p n²) word operations and O(n²+pn) words on a supplied transitive order table.

Fix 0<ε<1, p=⌈16/ε⌉, r=2p+2 and s=(r+1)p. Fix the transitive orientation and vertex ranks before any query. The family contains every maximal clique of size at most s. For every weakly ordered quadruple and integer size h from 0 to n−1, take all vertices of the inner open interval and then the first eligible extra vertices of the outer open interval in rank order to reach h, whenever feasible. The family also contains each ε-dense union of p such fixed sets and 2p+2 singletons, allowing overlaps. There are at most (n+1) to the power s short candidates and at most n to the power 7p+2 long candidates, since there are at most n⁵ interval keys. [Published question](https://arxiv.org/html/2612.27179v1#S1.SS5.p8.1) · [Section 6 family](https://arxiv.org/html/2612.27179v1#S6.p11.1)

**Theorem 1.1 (Correct discrete recovery for arbitrary input cliques).**

Lean statement: `D5/S3/Combinatorics/Graph/Comparability/CliqueQuery.query_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Comparability/CliqueQuery.query_correct` (`✓ std3`). ∎

*Resolves.* `Problems/bourneuf-et-al-2026-comparability-clique-queries` (proved) by `D5/S3/Combinatorics/Graph/Comparability/CliqueQuery.query_correct`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bourneuf-et-al-2026-comparability-clique-queries","declaration_gid":"D5/S3/Combinatorics/Graph/Comparability/CliqueQuery.query_correct","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stéphan Thomassé (2026). *Clique Aggregation in Hereditary Graph Classes*. DOI: [10.48550/arXiv.2612.27179](https://doi.org/10.48550/arXiv.2612.27179). URL: <https://arxiv.org/abs/2612.27179v1>.

*Commentary.*

For any n, positive natural p, and n-by-n Boolean table of an irreflexive transitive relation, the input membership bits must select pairwise comparable vertices. Query returns a result. Its extension is a clique containing the input, and every omitted vertex has a recorded incomparable blocker in the extension. Every recorded blocker belongs to the extension. The output contains the extension. At size at most s it is exactly the extension and has no recovery record. Above s it is the assembled union along an increasing chain, using an accepted path of p transitions at a common height h with r≤h<n. The recovery record certifies weakly ordered keys, exact fixed padding, piece cardinality h and containment of each piece in its outer interval.

The extension scans candidates in label order and records the first incomparable current member for each rejection. Selected vertices stay selected, so every blocker remains valid. Only the long branch orders the extension. The interval table, window scans and layer sweeps return the same first feasible height and the same first predecessors as explicit search. The short branch also handles a singleton maximal clique and an empty query. When n=0, the unique maximal clique is empty and the binomial definition of density gives 0≥(1−ε)·0. The family then has one member.

Density of the long output. Consecutive cuts satisfy b≤d. For pieces at distance at least two, the right outer endpoint of the earlier piece is at or before the left outer endpoint of the later piece. Transitivity makes the pieces disjoint and complete to one another. The odd-indexed pieces alone give X≥ph/2 vertices in the output. At most r≤h vertices lie outside the pieces. A vertex in a piece has at most 3h+r≤4h non-neighbors among the X vertices, counting itself. Since p≥16/ε, both r≤εX/2 and 4h≤εX/2. Summing the degrees of piece vertices gives 2e≥(1−ε/2)²X²≥(1−ε)X²≥(1−ε)X(X−1). Thus the long union meets the exact binomial density condition. The Lean theorem certifies the discrete premises of this counting argument. [Section 6 density proof](https://arxiv.org/html/2612.27179v1#S6.p21.1)

Word-RAM analysis. Table lookups, bounded integer arithmetic and indexing of word arrays cost constant time. Fix p once from ε and use words wide enough for vertex indices, counters, products and addresses. For n≥1, the greedy extension and insertion ordering cost O(n²). For a long chain of width w≤n, one scan per vertex finds its first chain successor. For each of w left endpoints, tag every vertex above it with a suffix starting at its successor index. Difference-array writes and a prefix sum produce the row of exact counts in O(n+w) operations. The index takes O(n²) time and words including the supplied table.

At a tested height, there are m=2w−1 cut states. Two forward scans build all transition windows in O(m) operations since each pointer advances at most m times. In each layer, two endpoint writes for each active nonempty interval and a prefix sum mark coverage. A forward scan of the first active source extending past each destination returns its first predecessor where coverage is positive. Each layer costs O(m) operations. Keep p predecessor arrays for the current height and discard them before trying the next height. There are at most n heights. Backtracking takes O(p). Padding scans the ranked list once per piece up to a constant factor, and the union representation takes O(pn) operations and words. This gives O(pn²) operations and O(n²+pn) peak words. The forward scans and range counts store their own operation counters. This word model bounds the stated array algorithm and makes no claim about physical allocation, garbage collection or Lean execution time.

Graph-only preprocessing. On a labeled comparability graph, use the deterministic transitive orientation algorithm of McConnell and Spinrad with a fixed input enumeration and fixed implementation tie choices. Fix the original vertex labels as the rank order. Their linear bound is O(n+m) for an adjacency-list graph with m edges. Initializing and filling the dense table takes O(n²) time and words, with one Boolean entry set for each oriented edge. The same table applies to every query. This is a cited preprocessing result. [McConnell and Spinrad, Section 5](https://doi.org/10.1016/S0012-365X(98)00319-7)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Comparability/CliqueQuery.query_correct`
- Dependency: [D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation](IntervalInterpolation.md)
