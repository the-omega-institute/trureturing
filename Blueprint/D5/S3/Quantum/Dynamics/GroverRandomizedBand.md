# Randomized iteration counts on a symmetric Grover band

## Abstract

The unique minimax lottery over ordinary Grover iteration counts on a symmetric angle band.

**Theorem 1.1 (Chebyshev coefficients give the unique optimal lottery).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverRandomizedBand.minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverRandomizedBand.minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michel Boyer, Gilles Brassard, Peter Høyer, Alain Tapp (1998). *Tight Bounds on Quantum Searching*. URL: <https://arxiv.org/abs/quant-ph/9605034>.

*Commentary.*

On the band centered at pi/4, x=cos(2 theta) ranges over [-a,a] for a=sin(2h). An angle-independent lottery has an odd Chebyshev polynomial whose value at one is one. Interpolation at the alternating nodes bounds the uniform success. The nonzero exterior Lagrange weights force equality at every node. A finite Taylor expansion of the dilated Chebyshev polynomial gives nonnegative Chebyshev coefficients, so the equality case is realized by a probability distribution.

**Theorem 1.2 (The zero-iteration boundary).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverRandomizedBand.minimax_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverRandomizedBand.minimax_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single allowed count gets weight one. The first Chebyshev polynomial is the identity, and the guaranteed success is (1-a)/2.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/GroverRandomizedBand.minimax`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverRandomizedBand.minimax_zero`
- Dependency: [D5/S3/Quantum/Dynamics/GroverBandMinimax](GroverBandMinimax.md)
