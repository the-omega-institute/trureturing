# Fourier cancellation in parity blocks

## Abstract

Fourier cancellation in parity blocks.

**Definition 1.1 (Even vertex coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.evenVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.evenVertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Send the half-index to twice any integer representative in the full cyclic group.

**Theorem 1.2 (Integer representatives of even vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.evenVertex_intCast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.evenVertex_intCast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The even-vertex map doubles integer representatives.

**Theorem 1.3 (Character multiplication at even vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.frequency_mul_evenVertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.frequency_mul_evenVertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Multiplying an even vertex by a full frequency acts through half-order reduction of the frequency.

**Theorem 1.4 (Reduction of the half-order residue).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.halfReduction_halfCast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.halfReduction_halfCast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The half-order residue maps to zero.

**Theorem 1.5 (Diagonal Fourier coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.sum_diagonal_fiber_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.sum_diagonal_fiber_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

For every diagonal frequency, the sum of Fourier coefficients with that image-minus-input frequency vanishes when the original matrix has zero diagonal.

**Theorem 1.6 (Circulant and cross-block kernels).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.fourier_parity_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.fourier_parity_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The two diagonal Fourier terms over a sign-reversing half-frequency cancel within either vertex parity. The remaining terms in each same-parity block use the difference coordinate. The cross block is a sum of a difference kernel and a sum kernel.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.evenVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.evenVertex_intCast`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.fourier_parity_blocks`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.frequency_mul_evenVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.halfReduction_halfCast`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerBlocks.sum_diagonal_fiber_eq_zero`
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerArithmetic](GuptaSharpTwoPowerArithmetic.md)
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerFourier](GuptaSharpTwoPowerFourier.md)
