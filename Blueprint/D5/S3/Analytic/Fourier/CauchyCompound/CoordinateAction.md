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

**Theorem 1.5 (Same-coordinate actions compose).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two compositions agree on every simple product by successive replacement in the same slot. Their boundedness extends the equality to the entire product space.

**Theorem 1.6 (Distinct-coordinate actions commute).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_commute`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a simple product, updates in distinct slots commute. The dense linear span then gives equality of the two bounded compositions.

**Theorem 1.7 (Selected actions apply their operators to the selected factors).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.actOn_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.actOn_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The commuting product over a finite set of slots acts on a simple product by applying the assigned operator at each selected slot.

**Theorem 1.8 (Permutations transport coordinate actions).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.permuteLp_act`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.permuteLp_act` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pullback along the inverse coordinate permutation sends a simple product to the product with the factors permuted. An action in slot j is carried to the action in the image of j, with equality as bounded operators.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.actOn_pure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_commute`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_mul`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.act_pure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.denseSpan_pure`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.norm_act_le`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.permuteLp_act`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction.pure`
