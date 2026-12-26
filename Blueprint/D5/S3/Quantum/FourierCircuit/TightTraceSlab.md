# Schur moment stability and the strict Bell trace cap

## Abstract

Schur moment stability and the strict Bell trace cap

**Theorem 1.1 (Bound the displacement between the extreme centered eigenvalues).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.epsilon_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.epsilon_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The spectral upper bound and the Schur norm inequality force the displacement below 57/10000.

**Theorem 1.2 (The Schur second moment limits the central weight).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.central_weight_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.central_weight_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Using the squared spectral bounds and central coordinate magnitude, the mass of the central coordinate is less than 24/10000.

**Theorem 1.3 (The Schur first moment supplies two large extreme weights).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.extreme_weight_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.extreme_weight_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A normalized three-point weight vector with the stated centroid and the small central weight has both extreme weights greater than 4935/10000.

**Theorem 1.4 (The opposed-extreme trace pairing strictly exceeds two).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.proper_pairing_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.proper_pairing_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From the actual side-factor bounds and the square-root product of extreme weights, the matrix pairing is greater than two.

**Theorem 1.5 (The three literal cross-matrix entries contradict the Bell test).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_matrix_test_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_matrix_test_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With opposite signs on the extreme matrix coordinates and the central coordinate unchanged, the assumed bound at two is impossible. Supply of this Bell test and the determinant orientation remains an explicit physical obligation.

**Theorem 1.6 (Centered variance and the Schur norm force a large spectral radius).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace slab and the two norm bounds imply r>2/3.

**Theorem 1.7 (The radical cap forces an exact rational upper spectral window).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_upper_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The displayed squared radical equality and upper cap imply r²<44709/100000.

**Theorem 1.8 (Actual extreme and central square-root factors obey one-sided bounds).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_factor_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_factor_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative factors with the displayed eigenvalue product squares give the needed two extreme comparisons and the central factor lower bound.

**Theorem 1.9 (The complete scalar Schur and matrix Bell slab is impossible).**

Lean statement: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.slab_matrix_no_go`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/TightTraceSlab.slab_matrix_no_go` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combine the exact radius window, displacement, centroid and second-moment bounds, with the three actual cross-matrix entry identities. The displayed premises include the frame-supplied norm and radical cap, and the signed Bell test. The physical Gram factorization and proof that these premises hold on the full tight-U tetrahedron slab are established in the accompanying mathematical argument rather than formalized here.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_factor_bounds`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.actual_matrix_test_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.central_weight_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.epsilon_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.extreme_weight_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.proper_pairing_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.slab_matrix_no_go`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_lower_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/TightTraceSlab.spectral_upper_bound`
