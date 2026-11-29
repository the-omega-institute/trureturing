# The Lower Detour Different-Distance Number of Barbells

## Abstract

The least order of an inclusion-maximal detour different-distance set in a barbell.

**Theorem 1.1 (Least maximal order).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), (2 \leq d \land 1 \leq L) \implies \operatorname{IsLeast}\left(\operatorname{maximalOrders}\left(d, L\right), \operatorname{arithmeticNumber}\left(d, L\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lower_detour_different_distance` (`✓ std3`). ∎

*Resolves.* `Problems/alsinai-ahmed-barbell-lower-detour-number` (proved) by `D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lower_detour_different_distance`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alsinai-ahmed-barbell-lower-detour-number","declaration_gid":"D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lower_detour_different_distance","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Problem 4.3 (page 13) asks “Determine ddD for lollipops, barbells and tadpoles, and both numbers for grids, sunlets, snakes and generalized Petersen graphs.” Here the D in ddD is a subscript. The theorem takes the barbells of Theorem 2.8 with clique order d+1 and bridge length L, which is one more than the number of interior bridge vertices.

Cuts bound the support of a native simple walk, and the consecutive bridge walk with full clique portions attains the bound. A detour different-distance set selects at most one vertex in each nonattachment class. Compression gives an odd-step bridge progression with two optional side labels, restricted by the endpoint exclusions and midpoint closure. Every admissible extension lifts while keeping the selected representatives. This identifies the two sets of maximal orders. The whole bridge supplies a candidate and the arithmetic minimum is attained.

To classify bridge sets with at least two points, shift their indices by one and apply the lollipop progression lemma with path length L+1 and auxiliary clique parameter L+2. The shift preserves cardinality and midpoint closure. Every shifted index is at most L+1, which rules out a mixed collision. Subtract one from the resulting start to recover the bridge progression.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lower_detour_different_distance`
- Dependency: [D5/S3/Combinatorics/Graph/Barbell/Definitions](Definitions.md)
- Dependency: [D5/S3/Combinatorics/Graph/Lollipop/DetourDistance](../Lollipop/DetourDistance.md)
