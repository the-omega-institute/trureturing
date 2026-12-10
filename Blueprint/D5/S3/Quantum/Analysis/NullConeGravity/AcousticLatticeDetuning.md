# Positive acoustic detuning on the integer lattice

## Abstract

The squared integer area controls positive acoustic detuning under a sharp three-mode cutoff.

**Theorem 1.1 (A lower gap inequality and near-collinear witnesses).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/AcousticLatticeDetuning.acoustic_lattice_detuning`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/AcousticLatticeDetuning.acoustic_lattice_detuning` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized mismatch is the sum of the two input lengths minus the length of their sum. For nonzero integer inputs, a positive mismatch satisfies the polynomial lower inequality when all three lengths are bounded by a common radius of at least one.

The product of two differences of squared lengths equals four times the squared integer area. A nonzero area is at least one. In the zero-area case, a positive mismatch forces the output length to equal the absolute difference of the input lengths. The gap is then twice the smaller input length, which is at least two.

For the neighboring modes with coordinates (n, 1, 0) and (n + 1, 1, 0), the squared area equals one and the two lengths differ by at most one. The output length bounds both inputs. The same identity gives an upper bound that matches the leading inverse-cubic scale. These are arithmetic bounds for the dispersion mismatch. The cubic matrix entries and their operator domains require their separate pressure-model calculation.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/AcousticLatticeDetuning.acoustic_lattice_detuning`
