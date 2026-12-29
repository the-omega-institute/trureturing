# Actual matched tetrahedral qubit triangle phase obstruction

## Abstract

VirtualOrbitTetraBargmann

**Theorem 1.1 (Tetrahedral spinor triangle has nonzero imaginary Bargmann product).**

Lean statement: `D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann.tetra_cycle_pure_imaginary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann.tetra_cycle_pure_imaginary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three actual normalized qubit spinors whose pair overlap squared masses are all one third have purely imaginary nonzero cyclic product. The literal complex Gram determinant vanishes in dimension two; expanding its rank-two identity at the three unit masses, then taking its real part and using the cyclic product squared norm, gives the result. The coordinate expressions are the same as QubitPivot, but this independent finite proof needs no imported Bloch or quantum matrix infrastructure.

**Theorem 1.2 (Matched tetrahedral qubit triangles cannot have all imaginary relative edge products).**

Lean statement: `D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann.matched_tetra_triangles_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann.matched_tetra_triangles_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two actual normalized tetrahedral spinor triangles cannot satisfy the three cyclic real-cross-zero equations, because their relative cyclic product is both purely imaginary and real, yet nonzero. The partial swapped-orbit geometry that produces these triangles, the virtual packet construction and the strict triangle consequence remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann.matched_tetra_triangles_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann.tetra_cycle_pure_imaginary`
