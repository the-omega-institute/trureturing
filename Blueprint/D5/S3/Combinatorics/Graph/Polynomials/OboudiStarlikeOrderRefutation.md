# Oboudi's Conjecture 3 on starlike trees is false

## Abstract

A ten-vertex counterexample to Oboudi's lexicographic comparison of starlike trees.

**Theorem 1.1 (Refutation of Conjecture 3).**

$$\neg (\forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \forall a \in \operatorname{Fin}\left(k\right) \to \mathbb{N},\; \forall b \in \operatorname{Fin}\left(k\right) \to \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \forall H \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; (\left(\left(\left(\left(\left(\left(\left(\operatorname{Antitone}\left(a\right) \land \operatorname{Antitone}\left(b\right)\right) \land (\forall i \in \operatorname{Fin}\left(k\right),\; (2 \le \operatorname{a}\left(i\right) \land 2 \le \operatorname{b}\left(i\right)))\right) \land \operatorname{IsTree}\left(G\right)\right) \land \operatorname{IsTree}\left(H\right)\right) \land \operatorname{maxDegree}\left(G\right) = k\right) \land \operatorname{maxDegree}\left(H\right) = k\right) \land \operatorname{HasArms}\left(G, a\right)\right) \land \operatorname{HasArms}\left(H, b\right)) \Rightarrow (\operatorname{LexGreater}\left(a, b\right) \Leftrightarrow \operatorname{GraphGreater}\left(H, G\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/oboudi-2013-starlike-tree-order` (refuted) by `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oboudi-2013-starlike-tree-order","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Reza Oboudi (2013). *On the largest real root of independence polynomials of graphs, an ordering on graphs, and starlike trees*. DOI: [10.48550/arXiv.1303.3222](https://doi.org/10.48550/arXiv.1303.3222). URL: <https://arxiv.org/abs/1303.3222v1>.

*Commentary.*

Oboudi states the equivalence in arXiv:1303.3222v1, §6, Conjecture 3, printed p. 13. Both graphs are trees of order n and maximum degree k. The starlike-tree definition introducing Figure 3 is in §4, printed p. 6. HasArms means that a vertex equivalence labels the degree-k center by none and its complement by pairs consisting of an arm index and a position on that arm. The induced adjacency joins consecutive positions of the same arm. The path for entry a(i) has a(i) − 1 vertices, and likewise for b.

LexGreater uses a strictly greater entry at the first differing index. GraphGreater(H, G) requires distinct independence polynomials, with the polynomial of H at most that of G on the entire interval from the greatest real root of the polynomial of H to zero. The coefficient of degree r counts all r-element independent vertex subsets, including the empty subset for r = 0.

The tuples (6, 3, 3) and (5, 5, 2) give paths of orders (5, 2, 2) and (4, 4, 1) after center deletion. The first tuple leads lexicographically. The second polynomial minus the first is x⁴(1 + 3x), positive at −1/32. The greatest real root of the second polynomial is strictly below −1/32. The required inequality therefore fails at a point in its own comparison interval. The prefix sums cross, so Theorem 14 does not apply. The neighboring totality question for the graph order remains open here.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result`
