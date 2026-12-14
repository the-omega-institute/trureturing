# Maximal chains of preorder lattice points

## Abstract

Encode all maximal chains by feasible words and prove the endpoint exchange.

**Theorem 1.1 (Exchange at the first differing coordinate).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.exchange_at_first_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.exchange_at_first_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

Take two feasible points of full weight. At the first coordinate where the earlier point is larger, intersect the tight ideals of the later point that contain that coordinate. The intersection contains a coordinate where the later point has a surplus. Transferring one unit from the surplus to the first coordinate preserves every ideal bound and gives a point earlier in decreasing lexicographic order.

**Definition 1.2 (Feasible words parametrize all facets).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.wordFacetEquiv`

*Formalization.* `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.wordFacetEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

A face is a nonempty chain of feasible natural vectors in the coordinatewise order. Below full weight, increment a coordinate outside the union of tight ideals. Maximal chains start at zero and have one unit step at each rank through the size of the ground set.

Reading the step coordinates gives a feasible word. Taking all prefix counts recovers the chain. Each facet has one more vertex than the size of the ground set.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.exchange_at_first_difference`
- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.wordFacetEquiv`
