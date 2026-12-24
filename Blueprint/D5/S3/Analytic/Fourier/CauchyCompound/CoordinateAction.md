# Bounded coordinate actions on complex product L²

## Abstract

Bounded coordinate actions on complex product L².

**Definition 1.1 (Simple products in complex product L²).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.pure`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.pure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pointwise product of scalar L² representatives defines a cube L² vector. Fubini applied to the product of squared norms proves square integrability.

**Theorem 1.2 (Simple products have dense linear span).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.denseSpan_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.denseSpan_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector orthogonal to all simple products integrates to zero on every measurable rectangle. Those rectangles generate the product σ-algebra and are closed under intersections. The vector measure with the orthogonal vector as its density therefore vanishes, so the vector is zero.

**Theorem 1.3 (A coordinate action is bounded by the scalar operator norm).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.norm_act_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.norm_act_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split the measure-preserving product into one scalar coordinate and the remaining coordinates. On the section graph, integrate the squared scalar norm inequality by Fubini. The graph contains every simple product in its input projection, so the bounded linear action extends by density.

**Theorem 1.4 (The action on a simple product replaces one factor).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed remaining coordinates, the section is a scalar multiple of its one-coordinate factor. Complex linearity preserves that scalar and applies the operator to the chosen factor.

**Theorem 1.5 (Distinct-coordinate actions commute).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_commute`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a simple product, updates in distinct slots commute. The dense linear span then gives equality of the two bounded compositions.

**Theorem 1.6 (Selected actions apply their operators to the selected factors).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.actOn_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.actOn_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The commuting product over a finite set of slots acts on a simple product by applying the assigned operator at each selected slot.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.actOn_pure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_commute`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_pure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.denseSpan_pure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.norm_act_le`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.pure`
