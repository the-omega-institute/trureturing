# A root-free physical qubit Gram guard for raw RT tables

## Abstract

A root-free physical qubit Gram guard for raw RT tables

**Theorem 1.1 (A positive raw minor and the cleared residual exactly certify actual complex spinors).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with raw entries and real diagonals a,c at two anchors; their squared minor must be positive. The cleared Schur identity is necessary by the literal two-column Lagrange identity and sufficient by explicitly rebuilding a pair of complex coordinates for each ray. The test itself has neither division nor roots. Only the realizing witness uses square roots. Orthogonal anchors are allowed.

**Theorem 1.2 (A Hermitian raw target needs only the complementary residual block).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_guard_iff_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_guard_iff_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The polynomial residual already vanishes along the selected anchor rows and columns once their real diagonals and Hermitian symmetry are fixed. For the four-record target only the other two-by-two Hermitian block must be tested; no raw positivity or vector realization is assumed.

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

Dividing reconstructed spinors by the square roots of their actual positive diagonal masses realizes precisely the normalized table. This supplies the physical input to the independent one-oriented-triangle readout, not stationarity or a full resource-recovery theorem.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.normalize_raw_physical`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_guard_iff_complement`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_guard`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.raw_physical_iff_pivot_or_rankOne`
