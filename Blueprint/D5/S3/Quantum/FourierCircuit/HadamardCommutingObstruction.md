# Paired Born data and Bell positivity exclude a commuting Hadamard branch

## Abstract

Paired Born data and Bell positivity exclude a commuting Hadamard branch

**Theorem 1.1 (Paired Fourier triangle tests bound each individual site dot).**

Lean statement: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.paired_coordinate_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.paired_coordinate_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the three site dots sum to zero, the two signed Heron inequalities force every individual dot to have magnitude less than three quarters. Unlike a summed energy estimate, this bound transfers separately to every spectral coordinate exposed by a Hadamard site pair.

**Theorem 1.2 (Literal Bloch factors have orthogonal Hadamard mode columns).**

Lean statement: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_mode_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_mode_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transform the actual real Bloch columns by the same Hadamard that diagonalizes their site Gram. Their Gram is exactly diagonal. Thus the three displayed cross-mode expansions are built from the original columns, not a separate singular-vector choice or a diagonal surrogate.

**Theorem 1.3 (The two common site modes give the original cross Pauli matrix).**

Lean statement: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_cross_12`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_cross_12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For sectors one and two, their distinct zero columns leave just shared modes zero and three. The other two pair formulas follow cyclically. The squares of the singular amplitudes are products of the paired diagonal eigenvalues; supplying the physical Bell cap still uses the two-mode positivity adapter.

**Theorem 1.4 (The three literal Hadamard site readouts cannot pass all three Bell caps).**

Lean statement: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.commuting_Hadamard_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.commuting_Hadamard_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take three commuting rank-three marginal Grams with this real Hadamard site frame, distinct kernel axes and the displayed trace-normalized spectra. Paired Heron applied only to pairs incident to site zero forces the nonzero eigenvalues above one half. Some pair of the three fourth-mode eigenvalues has product at least one; the other shared mode already has amplitude strictly above one. This contradicts its two-mode Bell cap. No cyclic equality of spectra, arrowhead shear, unrestricted simultaneous diagonalization or MUB-six solution is asserted.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_cross_12`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_mode_gram`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.commuting_Hadamard_exclusion`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.paired_coordinate_cap`
