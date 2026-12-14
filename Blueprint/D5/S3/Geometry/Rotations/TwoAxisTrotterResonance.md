# Two-axis splitting at a full turn

## Abstract

The second-order Euclidean splitting error at a full turn.

**Theorem 1.1 (Fourth-order scalar defect).**

Lean statement: `D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.scalar_fourth_order`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.scalar_fourth_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

For two nonzero axis vectors, subtract the cosine of the summed-axis half-angle from the real part of the step lift. As the positive step size h tends to zero, the defect is C h⁴ plus a remainder of order o(h⁴), where C is the squared cross-product length divided by 96. This coefficient is zero for parallel axes. The cosine expansions give C using the Euclidean dot and cross products.

**Theorem 1.2 (Sharp full-turn limit).**

Lean statement: `D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.tendsto_resonant_trotter_error`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.tendsto_resonant_trotter_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

Suppose the cross product is nonzero and the summed-axis length r is a positive integral multiple of two pi. Multiply the Euclidean operator norm of the error by the square of the step count. The limit is the squared cross-product length divided by 24r. Factoring the difference of two cosines yields the shift of the powered half-angle. The absolute sine of that shift, multiplied by two, is the operator error.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.scalar_fourth_order`
- Truth anchor: `D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.tendsto_resonant_trotter_error`
- Dependency: [D5/S3/Geometry/Rotations/QuaternionOperatorNorm](QuaternionOperatorNorm.md)
