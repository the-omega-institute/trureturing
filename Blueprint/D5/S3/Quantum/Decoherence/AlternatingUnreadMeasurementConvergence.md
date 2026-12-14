# Convergence of Alternating Unread Measurements

## Abstract

Sharp convergence, physical attainers and finite termination for alternating unread measurements.

Let U carry first-basis coordinates into second-basis coordinates. The overlap B has second-basis rows and first-basis columns. Its entries are squared norms of entries of U. The two label sets are disjoint vertices, and a positive entry joins its column to its row.

**Theorem 1.1 (The component residual contracts in Hilbert–Schmidt norm).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pair_hilbert_schmidt_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pair_hilbert_schmidt_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the component average before applying the pair powers. The real and imaginary parts of its diagonal have zero component sums. Their squared norms are bounded by the full squared Hilbert–Schmidt norm, and unitary conjugation preserves the output norm.

**Theorem 1.2 (The relative Hilbert–Schmidt bound is sharp).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_pair_hilbert_schmidt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_pair_hilbert_schmidt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real direction in the centered Gram eigenspace gives a diagonal input with zero component average. It realizes the same least constant as the coordinate half-return estimate.

**Theorem 1.3 (A finite pair count suffices exactly at zero centered rate).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive singular value gives a positive sharp constant for every finite positive pair count. At zero centered rate the first pair gives the limit.

**Theorem 1.4 (Flat support blocks characterize finite convergence).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For one pair, compare its second-basis diagonal with the transported component average. Applying both maps to a single diagonal matrix unit recovers the overlap entry and its required common value.

**Theorem 1.5 (Pair powers converge to uniform component averages).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.tendsto_pair_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.tendsto_pair_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest subunit singular value is strictly below one. The geometric bound squeezes the squared Hilbert–Schmidt residual to zero.

**Theorem 1.6 (The pinchings commute exactly for flat overlaps).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pinchings_commute_iff_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pinchings_commute_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commuting idempotents have an idempotent product preserving every component trace. Conversely, the orthogonal component projection is self-adjoint for trace pairing, which reverses the two pinchings.

**Theorem 1.7 (A positive definite density state attains the rate).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.positive_density_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.positive_density_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real leading subunit eigenvector has zero component sums and zero trace. Add a sufficiently small multiple to the maximally mixed state. Every diagonal entry remains positive, and centering recovers exactly that multiple.

**Theorem 1.8 (State-dependent finite convergence also forces flatness).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_density_pairs_iff_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_density_pairs_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single positive definite witness has nonzero error after every finite positive pair count when the centered singular value is positive.

**Theorem 1.9 (Time zero depends on the starting domain).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.time_zero_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.time_zero_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At time zero the error is the initial residual itself. The least constant is one if some allowed input has a nonzero residual and zero otherwise.

**Theorem 1.10 (The induced norm has the same sharp constant).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_induced_hilbert_schmidt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_induced_hilbert_schmidt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared input norm is the sum of the squared projection and residual norms. A centered diagonal direction has zero projection, so it also attains the induced bound.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_density_pairs_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.finite_pairs_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pair_hilbert_schmidt_bound`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.pinchings_commute_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.positive_density_attains`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_induced_hilbert_schmidt`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.sharp_pair_hilbert_schmidt`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.tendsto_pair_readout`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.time_zero_rate`
- Dependency: [D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements](AlternatingUnreadMeasurements.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../Foundation/FiniteStateChannel.md)
