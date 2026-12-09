# Vertices and graded posets in Clarke–Davis–Higashitani Remark 4.4

## Abstract

Match two-row preorder polytope vertices with isomorphism classes of graded posets.

**Theorem 1.1 (The vertex and poset maps are inverse).**

$$\forall n \in \mathbb{N},\; (\forall x \in V\left(n\right),\; posetToVertex\left(vertexToPoset\left(x\right)\right) = x) \land (\forall p \in P\left(n\right),\; vertexToPoset\left(posetToVertex\left(p\right)\right) = p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPoset_inverse` (`✓ std3`). ∎

*Resolves.* `Problems/clarke-davis-higashitani-2026-remark-44` (proved) by `D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPoset_inverse`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"clarke-davis-higashitani-2026-remark-44","declaration_gid":"D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPoset_inverse","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Oliver Clarke, Robert Davis, and Akihiro Higashitani (2026). *Vertices of preorder polytopes*. DOI: [10.48550/arXiv.2612.13283](https://doi.org/10.48550/arXiv.2612.13283). URL: <https://arxiv.org/html/2612.13283v1#S4.Thmthm4>.

*Commentary.*

Here V(n) is the set of real extreme points of the preorder polytope on the coordinatewise product of the n-element and two-element chains. Its inequalities are coordinate nonnegativity and the bound |I| on the sum over every lower ideal I. P(n) consists of order-isomorphism classes of finite posets with a least element. Every saturated chain from the least element to a given point has the same length. There are two points at each positive rank through n+1, which is the largest rank. A maximal point can occur below rank n+1.

Start with the sum of the inequality normals tight at a vertex. Sort its positive weights, take strict unions of principal ideals, and record the successive cardinality increments. Move upper-only steps before lower-only steps within each segment between diagonal steps. The increments distinguish the resulting canonical chains. One letter per column records a blank, an upper endpoint, a lower endpoint, both endpoints, or a diagonal step.

A word is accepted from the symmetric state and must end there. A lower letter enters the asymmetric state, a blank preserves the state, and an upper or double endpoint returns to the symmetric state. Diagonal letters are allowed only in the symmetric state. The vertex-side Boolean state corresponds to the cover-side state by false for symmetric and true for asymmetric.

In the cover path, digits 0, 1 and 2 from the symmetric state give blank, upper and double endpoint. Digit 3 opens an asymmetric run of digits 4 and 5. An empty run gives a diagonal letter. A nonempty run gives a lower letter, then blanks or lower letters for the nonfinal digits, and an upper or double endpoint for the last digit. The inverse recovers the run from its first lower letter through the first subsequent upper or double endpoint.

The normalized cover tables realize the poset by transitive closure with the least element adjoined. An isomorphism changes only labels within each rank. Conversely, reading covers in any two labels per rank and normalizing gives the same path. Decode its column word to the row moves and use their ideal increments as vertex coordinates. At n=0 the empty word pairs the unique empty-grid vertex with the poset consisting of the least point and two incomparable covers.

**Definition 1.2 (The explicit bijection).**

$$\forall n \in \mathbb{N},\; V\left(n\right) \equiv P\left(n\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPosetEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Oliver Clarke, Robert Davis, and Akihiro Higashitani (2026). *Vertices of preorder polytopes*. DOI: [10.48550/arXiv.2612.13283](https://doi.org/10.48550/arXiv.2612.13283). URL: <https://arxiv.org/html/2612.13283v1#S4.Thmthm4>.

*Commentary.*

The equivalence has forward map vertexToPoset and inverse map posetToVertex, with the two identities above.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPosetEquiv`
- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection.vertexPoset_inverse`
