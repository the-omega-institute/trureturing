# Spectral Cases of Alternating Unread Measurements

## Abstract

Unit-mode counts, overlap rank and special cases of the alternating measurement return.

Let U carry first-basis coordinates into second-basis coordinates. The overlap B has second-basis rows and first-basis columns. Its entries are squared norms of entries of U. The two label sets are disjoint vertices, and a positive entry joins its column to its row.

**Theorem 1.1 (Each component contributes one unit singular value).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.unit_singular_multiplicity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.unit_singular_multiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first-basis averaging matrix fixes the unit eigenvectors of the Gram matrix and kills all the others. Its trace counts the unit modes. The trace also counts the components because each component contributes one.

**Theorem 1.2 (The minimal overlap rank is the component count).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.rank_iff_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.rank_iff_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gram matrix has the same rank as the overlap. Equality with the component count means its only nonzero eigenvalues are unit ones.

**Theorem 1.3 (The physical first-basis return has the sharp return rate).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.sharp_first_basis_return`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.sharp_first_basis_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the full Gram power to each part of the centered input diagonal. After n positive returns the unsquared error constant is the largest subunit singular value raised to 2n.

**Theorem 1.4 (Return matrices transform under independent basis relabelings).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.return_reindex`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.return_reindex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the Gram product the row permutation cancels by reindexing the sum. The column permutation acts on both indices of the resulting return matrix.

**Theorem 1.5 (A fully uniform overlap gives global uniformity).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.uniform_overlap_one_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.uniform_overlap_one_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive row and column belongs to the same component. For example, all entries of a normalized Fourier basis have squared magnitude equal to the reciprocal of the dimension.

**Theorem 1.6 (The centered rotation rate is the absolute double-angle cosine).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.plane_rotation_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.plane_rotation_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When both sine and cosine are nonzero the overlap is connected. The Gram trace and the single unit eigenvalue leave cosine squared of twice the angle as its remaining eigenvalue.

**Theorem 1.7 (Two labels already allow arbitrarily slow rates).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.no_uniform_two_label_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.no_uniform_two_label_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive rotation angles tending to zero keep every overlap entry positive and make the centered singular value approach one.

**Theorem 1.8 (A singleton and a Hadamard block retain two masses).**

Lean statement: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.singleton_hadamard_one_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.singleton_hadamard_one_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The overlap has two flat components and hence two unit singular values. One pair retains the singleton diagonal entry and assigns half the total mass of the Hadamard component to each of its two entries.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.no_uniform_two_label_rate`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.plane_rotation_rate`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.rank_iff_flat`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.return_reindex`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.sharp_first_basis_return`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.singleton_hadamard_one_pair`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.uniform_overlap_one_pair`
- Truth anchor: `D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.unit_singular_multiplicity`
- Dependency: [D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence](AlternatingUnreadMeasurementConvergence.md)
