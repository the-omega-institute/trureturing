# A root-free physical qubit Gram guard for raw RT tables

## Abstract

A root-free physical qubit Gram guard for raw RT tables

**Theorem 1.1 (A positive raw minor and the cleared residual exactly certify actual complex spinors).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with raw entries and real diagonals a,c at two anchors. The first diagonal a and the raw principal minor a c minus the squared modulus of the cross entry must both be positive. The cleared Schur identity is necessary by the literal two-column Lagrange identity and sufficient by explicitly rebuilding a pair of complex coordinates for each ray. The test itself has neither division nor roots. Only the realizing witness uses square roots. Orthogonal anchors are allowed.

**Theorem 1.2 (The complementary residual block decides physical realization).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The polynomial residual already vanishes along the selected anchor rows and columns once their real diagonals and Hermitian symmetry are fixed. A positive first diagonal and positive anchor minor suffice to reduce the realization test to the complementary residual. For four records and two distinct anchors this is a two-by-two Hermitian block.

**Theorem 1.3 (One positive diagonal gives an exhaustive raw two-spinor test).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_pivot_or_rankOne`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_pivot_or_rankOne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the first anchor on any positive diagonal. Physical data have either a second anchor with positive minor and a vanishing cleared residual, or a literal one-row factorization. For actual spinors the minors are squared wedges; when none is positive, all wedges to that anchor vanish, so there is no singular inverse.

**Theorem 1.4 (Positive diagonals lift raw realizations to normalized physical qubits).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalize_raw_physical`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalize_raw_physical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dividing reconstructed spinors by the square roots of their actual positive diagonal masses realizes precisely the normalized table. This supplies the normalized spinors used in the one-oriented-triangle readout.

**Theorem 1.5 (A maximal oriented triangle determines the normalized cycles of positive raw tables).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalized_cycles_eq_of_raw_readouts`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalized_cycles_eq_of_raw_readouts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both raw tables must admit a two-spinor realization and have positive diagonals. Compute the principal minor from the entries two times the squared normalized overlap minus one. Equality of all normalized squared overlaps and of the imaginary part at a common maximal pivot then gives equality of every normalized complex cycle. The proof uses the zero-volume branch when that minor vanishes.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalize_raw_physical`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalized_cycles_eq_of_raw_readouts`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_complement`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_pivot_or_rankOne`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot](QubitPivot.md)
