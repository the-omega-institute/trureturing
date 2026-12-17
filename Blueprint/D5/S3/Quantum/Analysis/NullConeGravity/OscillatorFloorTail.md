# Oscillator floor deficit and centered concentration

## Abstract

A finite pairing-square budget controls the first absolute moment and positive tail of a centered law.

**Theorem 1.1 (Finite deficit and shifted Markov bound).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/OscillatorFloorTail.oscillator_floor_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/OscillatorFloorTail.oscillator_floor_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite band let d_i≥d_min>0 and |b_i|≤d_i. The sum S of d_i−√(d_i²−b_i²) equals the sum of b_i²/(d_i+√(d_i²−b_i²)). Each radicand is nonnegative. The denominator bound gives 0≤S≤(Σ b_i²)/d_min.

For an integrable probability law of a real X with mean zero and X≥−S almost everywhere, the pointwise bound |X|≤X+2S gives E|X|≤2S. The nonnegative shift X+S has mean S. Markov's inequality gives (ε+S) P(X≥ε)≤S for ε>0.

The moving radiation-window example supplies the lower spectral bound from explicit oscillator diagonalization. It uses the finite deficit estimate and the shifted Markov bound to establish weak concentration while the variance has a positive limit. [Joint radiation window limits](https://github.com/the-omega-institute/trureturing-experiments/issues/3045)

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/OscillatorFloorTail.oscillator_floor_tail`
