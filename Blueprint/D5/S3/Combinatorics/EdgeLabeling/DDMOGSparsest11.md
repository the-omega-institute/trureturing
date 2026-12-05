# Minimum arc count of a connected DDMOG at order 11

## Abstract

The minimum arc count of a connected DDMOG on eleven vertices is 18.

**Theorem 1.1 (The connected minimum at order 11 is 18).**

$$\operatorname{IsLeast}\left(\{m : Nat | \exists D \in \operatorname{Digraph}\left(\operatorname{Fin}\left(11\right)\right),\; \exists f \in \operatorname{Fin}\left(11\right) \to Int,\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \land \left(\operatorname{Connected}\left(\operatorname{U}\left(D\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(D, f\right) \land \operatorname{edgeCount}\left(D\right) = m\right)\right)\}, 18\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-ddmog-order-11` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-ddmog-order-11","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks for the connected minimum arc count by order and when it differs from MS(n). Definition 1.13 takes MS(n) over DDMOGs with no isolated vertices. Theorem 1.14 and Table 2 give MS(11) = 17. The authors report finding no connected example attaining that value at order 11. The connected minimum of 18 exceeds the published value by one.

The underlying simple graph U(D) is Digraph.toSimpleGraphInclusive. Asymmetry excludes loops and opposite arcs. In Definitions 1.1 and 1.2, the labeling is a bijection onto 1 through 11 and gives every vertex the same incoming label sum minus outgoing label sum. Multiplying each weight by its vertex label and summing cancels the endpoint products arc by arc. The label sum is positive, so the common weight is zero.

Connectedness gives positive degree at each vertex. The order-24 degree-sum bound gives 33 at most twice the arc count. Any example with fewer than 18 arcs thus has 17. The pointwise degree bound gives at least three at every vertex, and handshaking gives degree sum 34. Exactly one vertex has degree four and the other ten have degree three.

Use the consecutive labels as vertex names. In row v, column u has sign +1 for u to v, -1 for v to u, and 0 for no arc. The diagonal is zero and the matrix is skew-symmetric. The number of nonzero entries is four at the exceptional vertex and three elsewhere. The sum of each row's entries multiplied by their column labels is zero. Nonzero entries recover the underlying adjacency relation.

Completeness ensures that every assignment satisfying these conditions is included. For the degree-four labels 1 through 11, the kernel-checked counts are 0, 28, 0, 20, 0, 20, 0, 20, 0, 16, 0. Each of the 104 assignments has a proper set containing label 1 and closed under nonzero entries. Pull the set back along the labeling. Underlying adjacency preserves membership, so induction along a walk from label 1 keeps every vertex in the set. Connectedness would give a walk to an omitted label, a contradiction.

For attainment, index the vertices by Fin(11) and label index i by i + 1. Each pair below lists the tail and head in label coordinates.

(1,2), (1,3), (2,10), (2,11), (3,10), (4,2), (4,6), (5,1), (5,9), (6,11), (7,2), (7,6), (8,4), (8,7), (9,2), (9,3), (10,5), (11,8).

The 18 arcs are distinct and have no loops or opposites. In label order the incoming and outgoing sums both equal 5, 21, 10, 8, 10, 11, 8, 11, 5, 5, 8. The underlying spanning tree is rooted at label 1. Each of the following edges adds its second vertex to the reached set.

(1,2), (1,3), (1,5), (2,4), (2,7), (2,9), (2,10), (2,11), (4,6), (4,8). This proves attainment at 18. The exclusion of all smaller counts gives leastness.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.connectedArcCounts11_isLeast`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24](DDMOGSparsest24.md)
