# The leftmost Chebyshev maximum fixes the cutoff

## Abstract

The sharp cutoff for the symmetric Grover lottery on an asymmetric interval.

**Theorem 1.1 (Clipping an angle band has an exact threshold).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverBand/GroverAsymmetricCutoff.clipping_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBand/GroverAsymmetricCutoff.clipping_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michel Boyer, Gilles Brassard, Peter Høyer, Alain Tapp (1998). *Tight Bounds on Quantum Searching*. URL: <https://arxiv.org/abs/quant-ph/9605034>.

*Commentary.*

For x in [-b,a], the symmetric Grover lottery remains uniquely optimal while all positive maxima of its odd Chebyshev polynomial are in the interval. Evaluation at one is a strictly positive functional of their values, by interpolation at the squared positive nodes. When the leftmost maximum leaves the interval, a polynomial direction decreases the value on every remaining maximum. A sufficiently small step preserves nonnegative weights and strictly improves the guaranteed success.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBand/GroverAsymmetricCutoff.clipping_threshold`
- Dependency: [D5/S3/Quantum/Dynamics/GroverBand/GroverRandomizedBand](GroverRandomizedBand.md)
