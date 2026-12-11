# The spectral equality for directed-edge additive energy

## Abstract

The spectral equality for directed-edge additive energy.

**Definition 1.1 (Complex adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.complexMatrix`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.complexMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Coerce the entries of the adjacency matrix from the rationals to the complex numbers.

**Definition 1.2 (Directed-edge convolution).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.edgeConvolution`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.edgeConvolution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

For cyclic labels the convolution counts ordered pairs of directed edges with the prescribed sum.

**Definition 1.3 (Additive energy).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.edgeAdditiveEnergy`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.edgeAdditiveEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Sum the squares of the convolution values over all sums of two directed edges.

**Definition 1.4 (Spectral sharpness).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.SpectralSharp`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.SpectralSharp` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The directed-edge additive energy equals the square of the order times the trace of the fourth adjacency power.

**Theorem 1.5 (Spectral equality and Fourier support).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.spectralSharp_iff_sparseColumns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.spectralSharp_iff_sparseColumns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Parseval converts the energy into the fourth powers of the entrywise Fourier norms with the square-of-order factor. The trace excess is the sum of the same-column cross products of squared norms and the squared norms of the off-diagonal entries of the squared Fourier matrix. It vanishes exactly for sparse Fourier columns.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.SpectralSharp`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.complexMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.edgeAdditiveEnergy`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.edgeConvolution`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerEnergy.spectralSharp_iff_sparseColumns`
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerFourier](GuptaSharpTwoPowerFourier.md)
