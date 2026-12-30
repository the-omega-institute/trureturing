# Actual complementary Fourier mode transport derives all scalar anchor shape transitions

## Abstract

KramersAnchorMomentTransport

**Theorem 1.1 (Complementary component-array transport determines common normalization and shape-sum identities).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport.actual_three_anchor_moment_transitions`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport.actual_three_anchor_moment_transitions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inputs are all six literal complex component arrays at three anchors, with unit complementary row norms, vanishing component autocorrelations and the eight specified directed-coefficient transport equalities from cyclic relabeling of the common real triple tensor. Exact zero-sum adjacent-product Parseval and Heron identities give the component norm sums and squared differences. The literal transports then yield the common coefficient norm normalization and both required shape-sum transition identities. The native theorem proves the scalar transitions from these full array hypotheses; the derivation of the whole common quaternionic ray tensor is supplied by the preceding written geometric theorem.

**Theorem 1.2 (Actual transported components force the normalized shape quartic).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport.actual_transported_shape_quartic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport.actual_transported_shape_quartic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Using the just-derived moment transitions, the protected normalized shape eliminant theorem applies to the literal component profiles and their common transported discriminant. The positive scale, its discriminant normalization, the normalized common parameter and the distinction of the first two variances are retained explicitly. Neither a separate scalar offset equation nor a separate shape-sum equation is assumed. This is an exact algebraic obstruction on transported component data; it does not assert existence of a quaternionic or complex quartet, or full native quaternionic frame normalization.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport.actual_three_anchor_moment_transitions`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport.actual_transported_shape_quartic`
- Dependency: [D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination](KramersAnchorShapeElimination.md)
