# Alternating Rank-One Unread Measurements

## Abstract

Positive overlap components govern alternating rank-one unread measurements.

Let U carry first-basis coordinates into second-basis coordinates. The overlap B has second-basis rows and first-basis columns. Its entries are squared norms of entries of U. The two label sets are disjoint vertices, and a positive entry joins its column to its row.

**Theorem 1.1 (The squared norm deficit is a sum of row variances).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.overlap_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.overlap_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In each row expand the weighted squared deviations from the row mean. The row sums give the mean term and the column sums recover the original squared norm. The deficit vanishes exactly when the value on each positive edge agrees with its row mean.

**Theorem 1.2 (Pair powers in second-basis coordinates).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_readout_power`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_readout_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first pinching extracts the diagonal. The second pinching multiplies those weights by B and transports the resulting diagonal operator back to the first basis. Each intervening return multiplies by the transpose of B.

**Theorem 1.3 (Return powers in first-basis coordinates).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.first_basis_return`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.first_basis_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reading the first-basis diagonal after a whole pair supplies the final transpose. Independent changes of labels act by the corresponding row and column permutations. The return uses the Gram matrix in first-basis coordinates.

**Theorem 1.4 (Fixed operators have one coefficient per component).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed operator has a diagonal fixed by the Gram matrix. Apply the row variance identity to the real and imaginary parts and propagate equality along paths. Conversely, the two diagonals intertwine with U when they share a coefficient on each positive edge.

**Theorem 1.5 (Every component is balanced).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the entries in a component first by rows and then by columns. Every row and column within the component has its full mass there.

**Theorem 1.6 (Uniform component averages preserve the component masses).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each diagonal coefficient is the corresponding component trace divided by the number of its first-basis labels. This is the unique fixed operator with those component traces.

**Theorem 1.7 (Spectral weights for the two endpoints).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.return_spectral_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.return_spectral_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive semidefinite Gram matrix has a real orthonormal eigenbasis. The squared norms are quadratic forms in powers of that matrix. A second-basis endpoint after n plus one pairs gives exponent 2n plus one on its eigenvalues. A first-basis endpoint after n returns gives exponent 2n.

**Theorem 1.8 (Sharp rates after removing every unit mode).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.sharp_coordinate_rates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.sharp_coordinate_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Remove the unit eigenspace of the Gram matrix. The largest remaining singular value is zero if there are no remaining modes. For a positive remaining singular value, a real eigenvector attains the coordinate estimate. Kayalar and Weinert, Error bounds for the method of alternating projections, doi:10.1007/BF02551235, give the general two-projection norm formula.

**Theorem 1.9 (Component projectors are common to both bases).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_projector_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_projector_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The indicator diagonal in the first basis transports under conjugation by U to the indicator diagonal in the second basis. Its trace pairing with an operator gives the total input weight in the component.

**Theorem 1.10 (Every pair preserves component traces).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_mass_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_mass_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Move the common projector across the unitary using trace cyclicity. In each basis its diagonal form makes its trace pairing insensitive to discarded off-diagonal entries.

**Theorem 1.11 (The residual is Hilbert–Schmidt orthogonal to the fixed space).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each fixed matrix is diagonal and constant on each component. Its trace pairing with the centered input is a sum of component masses of the residual, which vanish by construction.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_balance`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_mass_invariant`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_projector_coordinates`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_orthogonal`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.component_readout_unique`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.first_basis_return`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.overlap_energy`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_fixed_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.pair_readout_power`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.return_spectral_energy`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.sharp_coordinate_rates`
- Dependency: [D5/S3/Quantum/Decoherence/ProjectedUnistochasticDynamics](ProjectedUnistochasticDynamics.md)
