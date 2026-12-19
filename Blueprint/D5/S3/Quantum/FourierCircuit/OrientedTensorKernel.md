# Constructive projective transport from literal paired tensor anchors

## Abstract

Constructive projective transport from literal paired tensor anchors.

**Theorem 1.1 (The actual three-anchor signed cofactor has nonzero determinant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_cofactor_invertible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_cofactor_invertible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three pairs with all pairwise source wedges and all pairwise companion wedges nonzero, their literal tensor-row signed cofactors form a nonzero bilinear annihilator with nonzero two-by-two determinant. The mixed anchor row contracts the cofactors to a nonzero product of four actual wedges.

**Theorem 1.2 (Rank at most three supplies the actual invertible projective map).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.rank_three_cofactor_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.rank_three_cofactor_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal tensor rows of the three paired anchors are independent by mixed wedge contractions. If the span of the entire row family has dimension at most three, those anchor rows span it. For every nonzero source vector the corresponding companion is a scalar multiple of its image under the invertible transport derived from the anchor cofactors.

**Theorem 1.3 (Raw wedge ratios force unit moduli across the family).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a supplied common transport with scalar multiplier of unit modulus at one anchor, the common nonzero squared-wedge factor on all three nonparallel anchor edges and one tested edge oriented from each other index to an anchor with nonzero source wedge, including indices that repeat an anchor ray, prove the transport invertible and every scalar’s squared modulus equal to one. The common factor equals the squared modulus of the transport determinant.

**Theorem 1.4 (Exact quadratic readout of the normalized metric).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized metric evaluated on a source vector is the sum of the squared moduli of the two transported coordinates divided by the determinant magnitude. The equality uses Lean's total division; the subsequent determinant and positivity theorem assumes an invertible transport.

**Theorem 1.5 (The actual normalized transport Gram is positive with determinant one).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_actual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit Hermitian coefficients describe the Gram of the invertible transport divided by its determinant magnitude. Its determinant is one and the quadratic readout is strictly positive on every nonzero source vector.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_actual`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_readout`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.rank_three_cofactor_transport`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_cofactor_invertible`
- Dependency: [D5/S3/Arith/Lattices/CofactorKernel](../../Arith/Lattices/CofactorKernel.md)
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual](../Recovery/ProjectiveTwist/ProductRayGramResidual.md)
