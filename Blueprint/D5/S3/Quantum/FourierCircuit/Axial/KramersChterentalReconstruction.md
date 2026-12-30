# Quaternionic reconstruction determinant and repeated profile

## Abstract

KramersChterentalReconstruction

**Theorem 1.1 (Reduced real coefficient determinant has exact unit-norm residual).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.reduced_determinant_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.reduced_determinant_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit 4 by 4 real quaternion-coordinate rows give the polynomial square plus its exact unit-norm residual, via ordinary determinant expansion.

**Theorem 1.2 (Published normalized reconstruction determinant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.reconstruction_determinant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.reconstruction_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient rows under the stated unit norm and r squared normalization yield the published determinant in Chterental–Đoković, arXiv:0708.4051, equations 5.2 and 5.5; this established determinant is credited.

**Theorem 1.3 (Determinant as squared axial numerator gap).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_axial_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_axial_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact quaternion coordinate formula converts the published scalar into a difference of axial numerators with no numerical approximation.

**Theorem 1.4 (Normalized reconstruction determinant is a literal selected squared-mass gap).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_profile_mass_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_profile_mass_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the displayed normalized initial and rotated profile masses, the determinant equals nine fourths times their squared difference. The identification with the selected actual quaternionic Fourier chart is established separately in written mathematics.

**Theorem 1.5 (Reconstruction singularity is equivalent to selected repeated mass).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_zero_iff_repeated_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_zero_iff_repeated_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal normalized masses are equal exactly when this determinant vanishes. This is a selected-row chart result, not a classification of all quaternionic triples or the general complex dimension-six MUB problem.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_axial_gap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_profile_mass_gap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.determinant_zero_iff_repeated_mass`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.reconstruction_determinant`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction.reduced_determinant_factor`
