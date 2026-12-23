# Finite preimages of separated syndromes

## Abstract

An image obstruction for one separated syndrome block bounds the support of every finite preimage.

An input term contributes a finitely supported output. Join two terms in a proposed preimage when their outputs share a nonzero labelled coefficient. At any output coordinate the graph puts all nonzero contributors in the same component.

The bit, check, block-index, and position types are arbitrary, and coefficients form an additive commutative monoid. The natural-valued distance vanishes on the diagonal and satisfies the triangle inequality. Every single input term has output diameter at most L. The finitely many labelled blocks are pairwise at distance at least gap > 0, and one block is outside the image of the additive map. The estimate applies to every finite Q whose image is their sum.

**Theorem 1.1 (A separated sum forces a long support path).**

$$gap \le L \cdot \operatorname{card}(\operatorname{supp}(Q))$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome.separated_preimage_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

Select the components that touch the obstructed block. If every path is too short to reach another block, restricting the input to the selected components gives a preimage of the obstructed block. Along a simple path, the cost is at most the single-term output diameter times the number of visited input terms. The latter is bounded by the support cardinality of the proposed preimage.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome.separated_preimage_bound`
