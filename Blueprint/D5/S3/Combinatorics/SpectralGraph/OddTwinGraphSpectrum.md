# Simple spectrum of the odd construction

## Abstract

Simple spectrum of the odd construction

**Theorem 1.1 (Simple spectrum of the odd construction).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum.oddAntiregularGraph_eigenspaces_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum.oddAntiregularGraph_eigenspaces_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The antiregular base has order at least two. The graph characteristic polynomial factors into pair-difference and pair-constant blocks. The even pair labels lie in the positive spectrum of twice the base Laplacian, which the rank-one quotient avoids. The modulo-four determinant separates the odd root-pair label. Each eigenspace of the resulting Laplacian has dimension at most one.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum.oddAntiregularGraph_eigenspaces_le_one`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/AntiregularLaplacian](AntiregularLaplacian.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/TwinGraphQuotient](TwinGraphQuotient.md)
