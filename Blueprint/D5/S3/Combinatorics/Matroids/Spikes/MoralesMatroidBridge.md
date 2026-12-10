# Matroid rank and ranks of column spans

## Abstract

Independence on each ground subset transfers the spike obstruction to any representation.

**Definition 1.1 (Representation by all independent subsets).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`

*Formalization.* `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every subset of the matroid ground, matroid independence holds exactly when the corresponding indexed columns are linearly independent over the chosen field.

**Theorem 1.2 (Finite subset ranks agree with span dimensions).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.finrank_span_image`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.finrank_span_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite subset of the ground of a represented matroid, the dimension of its column span is its extended matroid rank converted to a natural number. A matroid basis of the subset spans the same column space by maximality, and its cardinality computes both ranks.

**Definition 1.3 (The matroid of a finite column family).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.columnMatroid`

*Formalization.* `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.columnMatroid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ground is the full finite index type. The independent sets are exactly the sets of linearly independent columns. Dimension comparison proves the augmentation axiom.

**Theorem 1.4 (The obstruction depends only on matroid data).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.ringChar_eq_two_of_endpointRanks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.ringChar_eq_two_of_endpointRanks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each leg has rank two, so its two endpoints belong to the ground. The legs cover all endpoints. Use the ranks of individual legs, pairs meeting either anchor, and triples containing both anchors. For each endpoint, use the rank of its join with the first anchor leg, or with the second when the endpoint belongs to the first. These ranks supply the leg-span data in `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.ringChar_eq_two_of_leg_ranks`. Independence of the all-second transversal and dependence of the other four specified transversals then force characteristic two for every representing field.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.ringChar_eq_two_of_leg_ranks`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.columnMatroid`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.finrank_span_image`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.ringChar_eq_two_of_endpointRanks`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip](MoralesCommonTip.md)
