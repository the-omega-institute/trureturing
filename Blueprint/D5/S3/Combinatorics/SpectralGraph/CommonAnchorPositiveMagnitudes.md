# Positive magnitudes on an affine equation

## Abstract

Positive magnitudes on an affine equation

**Theorem 1.1 (The positive equation and strict cap).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes.exists_positive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes.exists_positive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For every finite index type, real coefficient families a and b, and real s and c, there exist strictly positive coordinates x with b · x = s and a · x < c exactly when signedAngleCriterion(s,c,b,a) holds. This includes an empty index type.

The attainable-sum test follows by the signs of the terms in the sum. Starting with all coordinates one, scaling or adding a positive single coordinate achieves the required sum. The first two cap alternatives give a nonnegative point strictly below the cap, which can be mixed with a positive point at the same b-sum. The last two alternatives give a nonnegative direction of b-sum zero and negative a-sum. For necessity orient the equation to s ≥ 0. If a positive b-coordinate exists, choose a minimum ratio a_j/b_j over those coordinates. Absence of the four alternatives makes this slope a lower bound for a on every coordinate, and forces the cap to be at most the slope times s. This contradicts strict slack. If there is no positive b-coordinate, feasibility forces all b-coordinates and s to vanish, and absence of the alternatives forces a ≥ 0 and c ≤ 0.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes.exists_positive_iff`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid](CommonAnchorSignAngleGrid.md)
