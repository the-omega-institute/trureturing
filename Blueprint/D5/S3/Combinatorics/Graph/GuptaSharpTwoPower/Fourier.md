# The cyclic Fourier matrix of rational adjacency

## Abstract

The cyclic Fourier matrix of rational adjacency.

**Definition 1.1 (Mixed-sign Fourier matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The row exponent has a negative sign and the column exponent a positive sign. The normalization is the reciprocal of the cyclic order.

**Definition 1.2 (Sparse Fourier columns).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.SparseColumns`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.SparseColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Every column has at most one nonzero entry.

**Theorem 1.3 (Unit action on support).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_mul_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_mul_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The cyclotomic minimal polynomial over the rationals is shared by the primitive root and its unit powers. Simultaneous unit multiplication of the row and column frequencies preserves zero entries.

**Theorem 1.4 (Hermitian Fourier matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_isHermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_isHermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The mixed-sign transform of a rational symmetric matrix is Hermitian.

**Theorem 1.5 (Frequency involution).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.exists_frequency_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.exists_frequency_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

A nonzero entry in every active column identifies its image under the involution. Hermitian symmetry pairs the support. The involution fixes every zero column and fixes zero frequency when the zero-frequency diagonal entry is nonzero.

**Theorem 1.6 (Fourier inversion).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The inverse transform uses the opposite signs and the reciprocal of the cyclic order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.SparseColumns`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.exists_frequency_involution`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_inverse`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_isHermitian`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier.fourierMatrix_mul_eq_zero_iff`
