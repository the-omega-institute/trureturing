# Real single-sheet density matrices

## Abstract

The six labelled single-sheet qubit families have concrete real four-dimensional densities and a common matrix interpretation of the critical Bloch beat.

The quaternion coordinates are ordered as 1, i, j, k. Each of three row families fixes a left imaginary unit, and each of three column families fixes a right imaginary unit. In each family the three vertex frames label the remaining cells. The observable for a cell (a, b) is the real matrix of quaternion multiplication q ↦ a q b. Each density is one quarter of the identity plus one quarter of the signed sum of its three observables. See the mathematical specification in request https://github.com/the-omega-institute/trureturing-requests/issues/1639.

**Theorem 1.1 (Recovery of all nine coefficients).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.coefficientMatrix_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.coefficientMatrix_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every family, real signed amplitude vector and cell, the trace of the density times that cell's observable equals the sum over the three frame labels of their amplitudes when their family cell matches the queried cell, with zero contributions elsewhere. The quaternion trace pairing gives four for matching cells and zero for distinct cells.

**Theorem 1.2 (Recovery at a family cell).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.coefficientMatrix_density_cell`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.coefficientMatrix_density_cell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every family, real amplitude vector and frame label, the coefficient at the corresponding cell is that label's signed amplitude. The three cells of each family are distinct.

**Theorem 1.3 (Unit trace).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every density in every family has trace one for all signed amplitudes. Each of the three observables is traceless, and the identity has trace four.

**Theorem 1.4 (Trace purity).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every family and signed amplitude vector, the trace of the square of the density equals the population purity. Its value is one quarter of one plus the sum of the squared amplitudes. The three observables square to the identity and anticommute in pairs.

**Theorem 1.5 (Orthogonal vertex frames).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.vertexFrame_orthonormal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.vertexFrame_orthonormal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each of the three vertex frames, the transpose of its matrix times the matrix is the identity. The calculation is checked on the rational frame entries before casting to the reals.

**Theorem 1.6 (Matrix dephasing in a vertex frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.frameDephase_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.frameDephase_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real retention factor, acting frame, family and signed amplitude vector, frame dephasing of the density gives the density with the acting component retained and the other two components multiplied by that factor. In frame coordinates the operation retains the diagonal and multiplies off-diagonal entries by the factor.

**Theorem 1.7 (Matrix realization of the critical beat).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.physical_blochBeat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.physical_blochBeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every acting frame, family and real amplitude vector, dephasing the density at retention one over the square root of eight, then squaring the real four-by-four matrix and dividing by the trace of the square, yields the density of the signed critical Bloch update.

**Theorem 1.8 (Real symmetry).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_isHermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_isHermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every density is Hermitian over the reals for all families and signed amplitudes. This follows from the symmetry of the quaternion observables.

**Theorem 1.9 (Characteristic polynomial at positive radius).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_charpoly`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_charpoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every family and amplitude vector with positive radius R, where R is the square root of the sum of squared amplitudes, the characteristic polynomial is the product of the squares of the two monic linear factors with roots (1 + R)/4 and (1 − R)/4. The quadratic identity for the signed observable sum restricts the eigenvalues to these two roots, and unit trace forces multiplicity two at each root.

**Theorem 1.10 (Positive semidefiniteness on the Bloch ball).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_posSemidef_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_posSemidef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every family and real amplitude vector, the density is positive semidefinite exactly when its squared populations are physical. Those populations are automatically nonnegative, so the condition is that the sum of squared amplitudes is at most one. The quadratic eigenvalue identity and trace also apply at zero radius.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.coefficientMatrix_density`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.coefficientMatrix_density_cell`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_charpoly`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_isHermitian`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_posSemidef_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_purity`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.density_trace`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.frameDephase_density`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.physical_blochBeat`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix.vertexFrame_orthonormal`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics](Dynamics.md)
