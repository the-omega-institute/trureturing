# First-difference edge colorings of finite products

## Abstract

The first differing coordinate selects a factor edge color. Prefix fibres give an exact edge density and a bound for each color.

**Definition 1.1 (Product edge labeling).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labeling`

*Formalization.* `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labeling` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francesco Di Braccio; Simon Griffiths; Pedram Noohi; Leo Versteegen (2026). *Decay-Ramsey Sequences*. DOI: [10.48550/arXiv.2610.20577](https://doi.org/10.48550/arXiv.2610.20577). URL: <https://arxiv.org/abs/2610.20577v1>.

*Commentary.*

For two distinct product vertices, take the least coordinate where they differ and use that factor's edge color. The product color records both the coordinate and the factor color. This construction is used for the question after Proposition 1.5 of Decay-Ramsey Sequences.

**Definition 1.2 (Graph of equal prefixes).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two vertices are adjacent exactly when they are distinct and agree at every coordinate below j.

**Theorem 1.3 (Containment in prefix fibres).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labelGraph_le_prefixGraph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labelGraph_le_prefixGraph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any factor label k at coordinate j, every product edge with label (j, k) lies in a single prefix fibre below j.

**Theorem 1.4 (Triangle avoidance for a product label).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labelGraph_cliqueFree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labelGraph_cliqueFree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the factor label graph of k at coordinate j contains no triangle, the product label graph of (j, k) contains no triangle. The three edges of a product triangle with that label would project to a triangle in the factor.

**Theorem 1.5 (Exact prefix-graph edge count).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph_card_edgeSet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph_card_edgeSet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite factors, let P count assignments to coordinates below j and T count assignments to the remaining coordinates. The prefix graph has exactly P times the binomial coefficient T choose two edges. The proof identifies its oriented edges with a prefix assignment and an oriented edge of the complete graph on the remaining assignments.

**Theorem 1.6 (Exact prefix-graph edge density).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph_edge_density`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph_edge_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite factors and product order N at least two, the prefix graph's edge count divided by N choose two equals (N − P) divided by P(N − 1), where P counts the prefix assignments.

**Theorem 1.7 (Edge bound for a single product label).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefix_mul_labelGraph_card_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefix_mul_labelGraph_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite nonempty factors, multiply the number of edges with label (j, k) by the number P of prefix assignments below j. The result is at most N choose two, where N is the product order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labelGraph_cliqueFree`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labelGraph_le_prefixGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.labeling`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph_card_edgeSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefixGraph_edge_density`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring.prefix_mul_labelGraph_card_le`
