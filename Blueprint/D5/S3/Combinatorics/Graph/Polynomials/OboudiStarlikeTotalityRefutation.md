# Refutation of Oboudi's fixed-order, fixed-degree totality guess

## Abstract

Two fourteen-vertex starlike trees of maximum degree four are incomparable in Oboudi's weak order.

**Theorem 1.1 (The weak order is not total on every starlike family).**

$$\neg (\forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \forall a \in \operatorname{Fin}\left(k\right) \to \mathbb{N},\; \forall b \in \operatorname{Fin}\left(k\right) \to \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \forall H \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; (\left(\left(\left(\left(\left(\left(\left(\left(\operatorname{Antitone}\left(a\right) \land \operatorname{Antitone}\left(b\right)\right) \land (\forall i \in \operatorname{Fin}\left(k\right),\; 2 \le \operatorname{a}\left(i\right))\right) \land (\forall i \in \operatorname{Fin}\left(k\right),\; 2 \le \operatorname{b}\left(i\right))\right) \land \operatorname{IsTree}\left(G\right)\right) \land \operatorname{IsTree}\left(H\right)\right) \land \operatorname{maxDegree}\left(G\right) = k\right) \land \operatorname{maxDegree}\left(H\right) = k\right) \land \operatorname{HasEndpointArms}\left(G, a\right)\right) \land \operatorname{HasEndpointArms}\left(H, b\right)) \Rightarrow (\operatorname{GraphAtLeast}\left(G, H\right) \lor \operatorname{GraphAtLeast}\left(H, G\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/oboudi-2013-starlike-tree-totality` (refuted) by `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oboudi-2013-starlike-tree-totality","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Reza Oboudi (2013). *On the largest real root of independence polynomials of graphs, an ordering on graphs, and starlike trees*. DOI: [10.48550/arXiv.1303.3222](https://doi.org/10.48550/arXiv.1303.3222). URL: <https://arxiv.org/abs/1303.3222v1>.

*Commentary.*

The totality sentence immediately precedes Conjecture 3 in §6 of arXiv:1303.3222v1, printed p. 13. It asks for at least one weak comparison for each pair in a family of fixed order and maximum degree. Conjecture 3 separately characterizes strict comparison by lexicographic order.

Section 4 defines T(a) by deleting a degree-k center and obtaining paths on a(i) − 1 vertices. The family display in §6 indexes by the tuple sum. The formula above uses n for vertex order, which is the tuple sum minus k plus one. For fixed k, the two indices give the same families. The frozen module OboudiStarlikeOrderRefutation supplies ArmVertex, HasArms and independencePolynomial. HasEndpointArms uses one labeling, requires center adjacency exactly at path position zero, and records the induced adjacency of the remaining paths. The two tuples are weakly decreasing with all entries at least two.

GraphAtLeast(G, H) is the weak order of §3. It requires the independence polynomial of G to be at most that of H throughout the closed interval from the greatest real root of G's polynomial to zero, as in the interval clause of the frozen GraphGreater definition. The coefficient of degree r counts independent vertex subsets of size r.

Let A and B have tuples (8, 3, 3, 3) and (5, 5, 5, 2). Their independence polynomials are obtained by splitting on whether the center belongs to the independent set and multiplying the contributions from the remaining paths. Each polynomial is negative at −1/4 and strictly positive for x ≥ −2/9, placing both greatest real roots in (−1/4, −2/9). The polynomial of B minus that of A is −320/4782969 at −2/9 and 9/78125 at −1/5. These points refute GraphAtLeast(A, B) and GraphAtLeast(B, A), respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation](OboudiStarlikeOrderRefutation.md)
