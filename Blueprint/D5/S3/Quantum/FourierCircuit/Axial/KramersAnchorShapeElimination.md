# Exact normalized anchor-shape quartic and two-scale obstruction

## Abstract

KramersAnchorShapeElimination

**Theorem 1.1 (Literal transported three-anchor moments force a quartic and determine the scale).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination.actual_three_anchor_shape_quartic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination.actual_three_anchor_shape_quartic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the literal squared-norm profiles of three complex arrays, vanishing self cross-correlations and two directed cubic-root coefficient transport equalities let the protected three-anchor Vandermonde theorem identify their signed discriminants. The positive scale cubed equals the square of this discriminant. Given the displayed mean-offset and shape-sum transition equations at the first two anchors, whose normalized variances are distinct, coefficient cancellation in the squared mean-skew relation gives the exact quartic for the common normalized parameter and the rational equation for the scale. The native theorem explicitly assumes the two scalar moment transitions; their full quaternionic frame derivation is written separately. This asserts neither an actual physical complex lift nor existence of a dimension-six quartet.

**Theorem 1.2 (Three distinct positive-scale quartic candidates are impossible).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination.shape_quartic_no_three_scales`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination.shape_quartic_no_three_scales` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three positive shape constants with product at least two, no three distinct normalized parameters satisfying the literal positive-scale interval can all be roots of the preceding shape quartic. The proof uses an exact polynomial shift and coefficient identity. Three distinct positive shifted roots would force the cubic coefficient strictly positive and the quadratic coefficient strictly negative because the linear and constant coefficients are positive. The actual shifted coefficients exclude that sign pattern. This also covers degree drops. Together with the scale relation this bounds actual face scales by two under the stated moment and normalization assumptions, not the existence of any surviving root or a quaternionic or complex quartet.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination.actual_three_anchor_shape_quartic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination.shape_quartic_no_three_scales`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersTripleVandermonde](../KramersTripleVandermonde.md)
