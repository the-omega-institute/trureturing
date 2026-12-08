# Radiation Wick window commutator and lattice samples

## Abstract

The vacuum-to-pair entry detects a difference in radiation Wick coefficients, and the torus supplies distinct sampling frequencies.

**Theorem 1.1 (The finite pair entry and the lattice sample family).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/RadiationWickWindowCommutator.radiation_wick_window_commutator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/RadiationWickWindowCommutator.radiation_wick_window_commutator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the ordered basis of the vacuum and the opposite-momentum pair, use a two-by-two block with diagonal entries zero and twice the real number coefficient. Its lower-left entry is the complex pair coefficient and its upper-right entry is its conjugate. The lower-left commutator entry is twice the first number coefficient times the second pair coefficient minus twice the second number coefficient times the first pair coefficient.

The squared length of the vector (n, m, 0) is injective in the natural numbers n and m with m positive and m squared at most n. For each natural L, the samples n = L squared plus i and m = j plus one use i below L squared and j below L. The image has L cubed elements and each sample is strictly below the square of twice L squared.

The finite statements supply the commutator entry and sample count for the exact isotropic radiation model. The operator domains and Fourier uniqueness belong to the continuum argument.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/RadiationWickWindowCommutator.radiation_wick_window_commutator`
