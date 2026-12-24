# Completely mobile visibility on five-point segment graphs

## Abstract

Ordinary and completely mobile mutual visibility both have maximum four on every segment disjointness graph of five planar points in general position.

**Theorem 1.1 (Exact maxima for ordinary and complete mobility).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result` (`✓ std3`). ∎

*Resolves.* `Problems/ndjatchi-2026-five-point-complete-mobile-visibility` (proved) by `D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ndjatchi-2026-five-point-complete-mobile-visibility","declaration_gid":"D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Christophe Ndjatchi, Teodoro Ibarra-Pérez, Hippolyte Séka, Hans Christian Correa-Aguado, V. H. Carrera-Escobedo (2026). *Mobile mutual-visibility of disjointness graphs of segments differs from the static visibility variants*. DOI: [10.48550/arXiv.2612.29284](https://doi.org/10.48550/arXiv.2612.29284). URL: <https://arxiv.org/abs/2612.29284v1>.

*Commentary.*

Section 8(4) asks about completely mobile visibility, requiring each robot to visit every vertex. The theorem covers every injective map of five points into the real plane with no collinear triple. The vertices of geometricSegmentGraph are actual closed segments, with set disjointness as adjacency.

A finite trace starts at its launch and consists of injective assignments of fixed labels to vertices. Each consecutive move slides one label along an edge into a previously vacant vertex and fixes every other label. At every state each pair of labels admits a shortest walk in the original host avoiding all other labels. For every label i and every host vertex v there must be a state s in the same trace with s(i) = v.

There is a fully covering trace for four labels, and every natural label count admitting such a trace is at most four. There is an ordinary mobile starting set of size four, and every ordinary mobile starting set has size at most four. The geometry proof checks that every orientation sign table satisfying the necessary conditions matches a representative up to point relabeling and global sign reversal. The induced permutation of unordered endpoint pairs identifies the actual closed-segment graph with one of three representative graphs.

Four-label certificates check legal moves, shortest-walk visibility and each label's visits to every vertex. Graph isomorphisms transport the whole trace while keeping robot identities fixed. For the ordinary upper bound, the first representative has one visible set of size at least five and it admits no slide through visible sets. On the second, each such set lies in a slide-closed component with a vertex omitted throughout. The third has no such visible set. For positive k, taking occupied sets along the labeled trace gives ordinary mobility, since even one label's visits suffice for collective coverage. The launch has k occupied vertices by injectivity. Applying this to the four-label witness gives the ordinary lower bound, and applying the ordinary upper bound gives the labeled upper bound. The case k = 0 satisfies the bound directly.

The result treats the five-point specialization of the completely mobile question and asserts existence of a launch for the four-label trace.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result`
