# Exact intrinsic shape-quartic discriminant and root simplicity

## Abstract

KramersShapeQuarticSimplicity

**Theorem 1.1 (Formal quartic discriminant factors into three minimal-shape factors).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit universal quartic discriminant formula, applied to the exact shape coefficients and elementary symmetric shape sums, equals the negative constant times the squared positive-sum factor and the squared product of the three cubic minimal-shape differences. The identity has no degree or positivity premise.

**Theorem 1.2 (Nonminimal positive shapes have strictly negative formal discriminant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any three positive real shapes each having cube different from two, the factored formal discriminant is strictly negative; no separate leading-coefficient condition is required.

**Theorem 1.3 (Every actual nonminimal shape-quartic root has nonzero polynomial slope).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_quartic_root_simple`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_quartic_root_simple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal theorem works with the literal protected shapeQuartic definition and its explicit polynomial derivative expression. A root where both vanish forces the formal discriminant zero by solving for the linear and constant coefficients and an exact polynomial identity, contradicting strict negativity. It includes any leading-degree drop, without an assumed nonzero leading coefficient. The analytic interpretation as physical face-root simplicity and its consequences for global quaternionic extension criticality remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_factor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_neg`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_quartic_root_simple`
- Dependency: [D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination](KramersAnchorShapeElimination.md)
