# Stability of the signed-pair margin

## Abstract

The squared norm above the signed-pair separation threshold controls displacement from an equally spaced profile.

**Definition 1.1 (A margin for signed coordinate sums).**

Lean statement: `D5/S3/Geometry/Distances/SignedRootMargin.HasMargin`

*Formalization.* `D5/S3/Geometry/Distances/SignedRootMargin.HasMargin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A real vector has margin g if every pair of distinct coordinates has both the absolute value of its sum and the absolute value of its difference at least g.

**Theorem 1.2 (Excess squared norm bounds the distance from equal spacing).**

$$\forall n \in \operatorname{Nat}\left(\right),\; \forall x \in \operatorname{Fin}\left(n + 1\right) \to \operatorname{Real}\left(\right),\; \forall g \in \operatorname{Real}\left(\right),\; \left(0 \le g \land \operatorname{HasMargin}\left(x, g\right)\right) \Rightarrow \left(\left(\exists p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \left(\forall i \in \operatorname{Fin}\left(n + 1\right),\; \forall j \in \operatorname{Fin}\left(n + 1\right),\; i \le j \Rightarrow \left|x\left(p\left(i\right)\right)\right| \le \left|x\left(p\left(j\right)\right)\right|\right) \land \sum_{i}(\left(\left|x\left(p\left(i\right)\right)\right| - i \cdot g\right)^{2} + \left(i \cdot g\right)^{2}) \le \sum_{i}(x\left(i\right)^{2})\right) \land \left(\forall i \in \operatorname{Fin}\left(n + 1\right),\; \forall j \in \operatorname{Fin}\left(n + 1\right),\; i \ne j \Rightarrow \left(g \le \left|i \cdot g + j \cdot g\right| \land g \le \left|i \cdot g - j \cdot g\right|\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/SignedRootMargin.margin_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Order the coordinate magnitudes. For any two real numbers, one of the absolute values of their sum and their difference is the absolute difference between their magnitudes. Consecutive magnitudes in the ordering therefore differ by at least g. Starting at index zero, the magnitude at index i is at least i times g.

Write each ordered magnitude as its equally spaced value plus a nonnegative excess. Its square equals the sum of the squares of those two pieces plus their nonnegative cross term. Summing gives the distance estimate. The equally spaced vector satisfies every signed-pair constraint and has zero displacement.

## References

- Truth anchor: `D5/S3/Geometry/Distances/SignedRootMargin.HasMargin`
- Truth anchor: `D5/S3/Geometry/Distances/SignedRootMargin.margin_stability`
