# Robust orientation-independent frame exclusion

## Abstract

Robust orientation-independent frame exclusion

**Theorem 1.1 (Rank-one Frobenius pairing).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.outer_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.outer_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite four-coordinate Frobenius pairing of two outer products equals the square of their vector dot product.

**Theorem 1.2 (Identity pairing gives diagonal trace).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.eye_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.eye_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pairing with the identity selects the four diagonal entries.

**Theorem 1.3 (Symmetric Frobenius pairing).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.fprod_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.fprod_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutativity of entrywise real scalar multiplication makes the finite pairing symmetric.

**Theorem 1.4 (Model cross-pairing expansion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.model_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.model_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit model built from the identity and rank-one corrections expands linearly against an arbitrary real four-by-four array.

**Theorem 1.5 (Exact model norm square).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.model_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.model_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given two orthogonal unit vectors, the model has squared Frobenius norm eleven halves.

**Theorem 1.6 (Squared defect expansion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.defect_expand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.defect_expand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite squared difference is the sum of individual squares minus twice their Frobenius pairing.

**Theorem 1.7 (Finite model Gram defect identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.actual_model_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.actual_model_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the stated trace, orthogonal unit directions and vanishing kernel pairing, the finite Frobenius sum gives the exact squared error. Physical extraction of these hypotheses is a separate written step.

**Theorem 1.8 (Three-sector defect identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.three_defects`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.three_defects` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three supplied defect identities and common readout sum imply the total squared error is the sum of the sector energies minus thirty-three halves.

**Theorem 1.9 (Exact square-root gap identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.lower_amgm_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.lower_amgm_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the two lower factors equals their arithmetic mean in squared coordinates minus an explicit quadratic correction, when the denominator does not vanish.

**Theorem 1.10 (Quadratic perturbation control for the lower singular factor).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.lower_amgm_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.lower_amgm_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the stated common error cap below one, the exact gap identity yields a one-sided quadratic correction without rounded estimates.

**Theorem 1.11 (Upper square-root factor bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.upper_amgm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.upper_amgm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegativity of the squared difference of the two square roots yields the arithmetic-mean upper bound.

**Theorem 1.12 (The summed favorable Bell margin exceeds six).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.scalar_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.scalar_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the four supplied spectral and Cauchy loss bounds, the rational margin holds when the supplied squared-error total is at most 9/200. Physical normal extraction and matrix singular-value assembly remain written rather than kernel-closed here.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.actual_model_defect`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.defect_expand`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.eye_trace`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.fprod_symm`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.lower_amgm_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.lower_amgm_identity`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.model_cross`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.model_norm`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.outer_pair`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.scalar_margin`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.three_defects`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RobustOrientationFree.upper_amgm`
