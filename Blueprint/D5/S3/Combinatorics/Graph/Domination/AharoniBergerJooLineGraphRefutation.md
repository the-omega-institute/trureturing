# A counterexample to Aharoni–Berger–Joó Conjecture 4.8

## Abstract

The line graph of K(2,3) has independent dominators of size at most one for every independent target.

**Theorem 1.1 (The six-edge complete bipartite counterexample).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/aharoni-berger-joo-2026-line-graph-independent-domination` (refuted) by `D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aharoni-berger-joo-2026-line-graph-independent-domination","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ron Aharoni, Eli Berger, Attila Joó (2026). *Global and local degree conditions for matchability*. DOI: [10.48550/arXiv.2609.07161](https://doi.org/10.48550/arXiv.2609.07161). URL: <https://arxiv.org/abs/2609.07161v1>.

*Commentary.*

Conjecture 4.8 concerns the maximum, over independent targets in the line graph, of the minimum size of an independent set dominating that target. The formal domain consists of finite loopless multigraphs with an edge, excluding graphs isomorphic to the five-cycle. Each edge occurrence gives its own line-graph vertex, and distinct occurrences are adjacent when their endpoints meet.

Both the target and its dominator are matchings. Every target edge must meet an edge of the dominator, with self-intersection allowed. The dominator can use edges outside the target. After clearing the positive maximum endpoint degree sum, the conjecture requires a target for which every such dominator satisfies the bound.

The graph K(2,3) has six edges, excluding the five-cycle by edge count. Each endpoint degree sum is five. An empty target uses the empty matching, a singleton dominates itself, and a two-edge target is dominated by one edge joining the left endpoint of its first edge to the right endpoint of its second. The two left vertices bound every matching by two. Every target therefore has a dominator of size at most one, whose size times five is strictly below six. The witness is connected and simple, so it also belongs to the convention that permits loops.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result`
