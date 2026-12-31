# Sparse Schur phase fiber: canonical channel and exact atom locking

## Abstract

SparseSchurPhaseFiber

Consumes protected FiniteKrausChannel and QuantumChannel. Exact phase pinning generalizes the credited AFTD anchored scalar mechanism. The sparse full graph fiber, tracial Clifford classification and ancilla minima remain written and exactly replayed.

**Theorem 1.1 (Projector diagonal is a nonnegative Kraus sum).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.projector_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.projector_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projector diagonal is a nonnegative Kraus sum.

**Theorem 1.2 (Fixed basis projectors eliminate every off-diagonal Kraus entry).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.diagonal_of_fixed_projectors`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.diagonal_of_fixed_projectors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fixed basis projectors eliminate every off-diagonal Kraus entry.

**Theorem 1.3 (Diagonal Kraus families act by the actual Schur coefficient).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.kraus_schur_action`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.kraus_schur_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Diagonal Kraus families act by the actual Schur coefficient.

**Theorem 1.4 (Canonical finite Kraus quantum channel is Schur on fixed basis projectors).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.fixed_projector_channel_schur`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.fixed_projector_channel_schur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Canonical finite Kraus quantum channel is Schur on fixed basis projectors.

**Theorem 1.5 (Nonzero exact normalized anchor arcs force the two imaginary phases).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.phase_pin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.phase_pin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero exact normalized anchor arcs force the two imaginary phases.

**Theorem 1.6 (Positive-weight Gram residual transfers to every phase atom).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.zero_residual_of_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.zero_residual_of_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive-weight Gram residual transfers to every phase atom.

**Theorem 1.7 (Every phase atom obeys the exact binary lock).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_phase_atoms`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_phase_atoms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every phase atom obeys the exact binary lock.

**Theorem 1.8 (Locked phase pairs give signed real products).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_pair_real`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_pair_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Locked phase pairs give signed real products.

**Theorem 1.9 (All phase-pinned mixture pair moments are real).**

Lean statement: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_mixture_real`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_mixture_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All phase-pinned mixture pair moments are real.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.diagonal_of_fixed_projectors`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.fixed_projector_channel_schur`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.kraus_schur_action`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_mixture_real`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_pair_real`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.locked_phase_atoms`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.phase_pin`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.projector_entry`
- Truth anchor: `D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber.zero_residual_of_mixture`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausChannel](../../Foundation/FiniteKrausChannel.md)
