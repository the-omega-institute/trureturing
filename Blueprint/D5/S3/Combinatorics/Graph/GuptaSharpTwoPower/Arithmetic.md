# Diagonal Fourier frequency fibers at powers of two

## Abstract

Diagonal Fourier frequency fibers at powers of two.

**Definition 1.1 (Half-order reduction).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.halfReduction`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.halfReduction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Reduce a residue modulo half the full cyclic order.

**Theorem 1.2 (Kernel of half-order reduction).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.halfReduction_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.halfReduction_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The kernel consists of zero and the half-order residue.

**Theorem 1.3 (Signs and diagonal-frequency fibers).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.reduction_and_diagonal_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.reduction_and_diagonal_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

An equivariant involution fixing zero preserves additive orders. After half-order reduction it sends each frequency to itself or its negative. If the reduced frequency changes, the full difference between the image and the original frequency has exactly two preimages. The two preimages differ by half the full order and belong to the same unit orbit.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.halfReduction`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.halfReduction_eq_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic.reduction_and_diagonal_fiber`
