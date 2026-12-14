# Maximal chains of preorder lattice points

## Abstract

Encode all maximal chains by feasible words and prove the endpoint exchange.

**Theorem 1.1 (Exchange at the first differing coordinate).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.exchange_at_first_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.exchange_at_first_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

Take two feasible points in decreasing lexicographic order. Only the later point needs full weight. At the first coordinate where the earlier point is larger, intersect the tight ideals of the later point that contain that coordinate. The intersection contains a later coordinate where the later point has a surplus over the earlier point. Transferring one unit from that coordinate to the first differing coordinate preserves every ideal bound and gives an earlier point.

**Definition 1.2 (Feasible words parametrize all facets).**

Lean statement: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.wordFacetEquiv`

*Formalization.* `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.wordFacetEquiv` (`✓ std3`).

*Citation.* Christos A. Athanasiadis and Frédéric Chapoton (2026). *Polytopes and posets associated to preorders*. DOI: [10.48550/arXiv.2605.26916](https://doi.org/10.48550/arXiv.2605.26916). URL: <https://arxiv.org/abs/2605.26916v1>.

*Commentary.*

For a nonempty ground set, Athanasiadis and Chapoton give the correspondence for the lattice-point poset of the opposite preorder in the proof of Theorem 1.5 on p. 11. Taking the opposite preorder as input gives the correspondence for the original preorder. Lean implements it as an equivalence between feasible words and facets of the order complex.

A face is a nonempty chain of feasible natural vectors in the coordinatewise order. Below full weight, increment a coordinate outside the union of tight ideals. Maximal chains start at zero and have one unit step at each rank through the size of the ground set.

Reading the step coordinates gives a feasible word. Taking all prefix counts recovers the chain. Each facet has one more vertex than the size of the ground set.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.exchange_at_first_difference`
- Truth anchor: `D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder.wordFacetEquiv`
