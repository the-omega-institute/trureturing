# Coherent midpoint overlap for ordinary Petz recovery

## Abstract

A midpoint matrix estimate for the overlap of two arbitrary conditional densities.

**Definition 1.1 (Matrix midpoint).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpoint`

*Formalization.* `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite complex square matrix Z, the midpoint M is (I + Z)/2.

**Definition 1.2 (Midpoint effect).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpointEffect`

*Formalization.* `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpointEffect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite complex square matrix Z, the midpoint effect E is (I + Re Z)/2, where Re Z is the Hermitian part (Z + Zᴴ)/2.

**Theorem 1.3 (Both midpoint Gram bounds).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpoint_grams_le_effect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpoint_grams_le_effect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite complex square matrix Z with ZᴴZ and ZZᴴ bounded above by I in Löwner order, both MᴴM and MMᴴ are bounded above by E. The differences are (I − ZᴴZ)/4 and (I − ZZᴴ)/4 respectively.

**Theorem 1.4 (Overlap of two positive semidefinite matrices).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.coherent_midpoint_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.coherent_midpoint_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and B be positive semidefinite complex matrices on the same finite index set and suppose ZᴴZ ≤ I and ZZᴴ ≤ I in Löwner order. The real trace of AZB is at most the product of the square roots of the real traces of A²E and B²E. Completing the square bounds Re(AZ) above by MᴴAM. Trace cyclicity and Hilbert–Schmidt Cauchy–Schwarz then use MMᴴ for A and MᴴM for B.

**Theorem 1.5 (Phase-aligned weights for two conditional states).**

Lean statement: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.conditional_midpoint_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.conditional_midpoint_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a and b be arbitrary complex density matrices on the same finite index set, suppose ZᴴZ ≤ I and ZZᴴ ≤ I in Löwner order, and let p and q be real with p + q = 1. There is a phase of modulus one such that its product X with Z satisfies XᴴX ≤ I and XXᴴ ≤ I. The trace of √a X √b equals the nonnegative real modulus x of the original trace of √a Z √b. For the midpoint effect of X, write u and v for its real traces against a and b. Both weights are in [0,1]. The square x² is at most uv, at most u, and at most v. The real trace of (pa + qb)X is 2(pu + qv) − 1. The conditional densities may be singular.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.coherent_midpoint_overlap`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.conditional_midpoint_weights`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpoint`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpointEffect`
- Truth anchor: `D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.midpoint_grams_le_effect`
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../../Foundation/FiniteStateChannel.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/General/LinearAlgebra/FramedCoefficient](../../../Zeros/GRH/Lib/General/LinearAlgebra/FramedCoefficient.md)
