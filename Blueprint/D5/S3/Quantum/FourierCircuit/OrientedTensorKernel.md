# The oriented tensor kernel constructs a projective spinor map

## Abstract

The oriented tensor kernel constructs a projective spinor map

**Theorem 1.1 (Three tensor rows annihilate their signed minor covector).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_anchor_minors`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_anchor_minors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The covector has four tensor coordinates, not one coordinate for each data record. A third pair of rays distinct from both anchors makes the covector nonzero in the two anchor bases. This is a constructive consumer of the four-ray residual, not another residual formula.

**Theorem 1.2 (A rank-one covector cannot cover three distinct paired rays).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.tensor_annihilator_invertible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.tensor_annihilator_invertible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonzero singular bilinear form factors into two nonzero linear forms. Each kills at most one anchor on its side. Therefore an annihilator of all three paired distinct anchors is invertible.

**Theorem 1.3 (The same covector gives the exact projective spinor transport).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.exact_projective_consumer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.exact_projective_consumer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rotate the transposed covector by the alternating matrix. The vanishing pairing is exactly the zero wedge with that transported source. The endpoint uses the literal two-component vectors without an intensity parametrization.

**Theorem 1.4 (The reconstructed Hermitian Gram normalizes to determinant one).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_det_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_det_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real determinant of the actual two-column Gram equals the squared modulus of the complex determinant. Dividing by the determinant modulus makes that Gram determinant one; the accompanying positivity endpoint checks the quadratic readout on every nonzero source.

**Theorem 1.5 (Three anchor edges and one edge per further ray suffice for unit phases).**

Lean statement: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After one anchor fixes the overall projective scale, the three nonparallel anchor edges fix both remaining moduli and the determinant scale. Each further ray needs just one nonparallel edge to an anchor. The equations are cross-multiplied and do not mistake a projective match for a raw-intensity match. Stationarity and general recovery are not inferred.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.exact_projective_consumer`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_det_one`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_anchor_minors`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.tensor_annihilator_invertible`
