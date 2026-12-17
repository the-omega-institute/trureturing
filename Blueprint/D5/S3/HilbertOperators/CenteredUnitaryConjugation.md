# Centered unitary conjugation

## Abstract

A norm bound for the centered average of two opposite unitary conjugations.

**Theorem 1.1 (The centered remainder and the double commutator).**

Lean statement: `D5/S3/HilbertOperators/CenteredUnitaryConjugation.centered_bound`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/CenteredUnitaryConjugation.centered_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be self-adjoint in a unital complex C*-algebra and let Y be any element. Conjugate Y by the unitary exponential at times t and minus t, then average the two values. The difference from Y has norm at most t squared divided by two times the norm of [X,[X,Y]].

The derivative of the conjugation orbit is the conjugated first commutator. In the centered path derivative, its evaluations at opposite times enter with opposite signs. The mean value bound and invariance of the norm under unitary multiplication give an upper bound on the speed proportional to the absolute time. Integrating the speed gives the factor one half.

In the Fourier cutoff proof, integrating the centered estimate over a uniform interval of length s centered at zero gives the factor s squared divided by twenty-four. The theorem supplies the bounded operator estimate used in that proof. [Spectral capture](https://github.com/the-omega-institute/trureturing-experiments/pull/2742) · [Cubic-scale energy](https://github.com/the-omega-institute/trureturing-experiments/blob/ce564e05978ca41e6811d98cbbcf3287f38fbe98/experiments/quantum-geometry/radiation-four-standing-cubic-energy/README.md)

## References

- Truth anchor: `D5/S3/HilbertOperators/CenteredUnitaryConjugation.centered_bound`
