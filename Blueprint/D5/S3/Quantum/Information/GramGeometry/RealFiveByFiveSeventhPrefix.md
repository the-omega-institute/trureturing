# Joint bounds on the sixth and seventh prefixes

## Abstract

Product zeros relate the sixth and seventh spectral prefixes of a flat Gram.

**Theorem 1.1 (A gap in the seventh eigenvalue prefix).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_seven_conditional`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_seven_conditional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a real positive semidefinite Gram on two five-dimensional factors give identity quadratic values on every real product. If its six largest raw eigenvalues sum to at least 65/3, its seven largest sum to strictly less than 574/25.

Two orthonormal product inputs have no leading-seven component. A third product input comes from a left or right hyperplane chosen according to the overlap of the first two right factors. Its energy in their span is at most three quarters. A tail trace gap follows by bounding the energy of the orthogonal component.

**Theorem 1.2 (An improved bound on the sixth eigenvalue prefix).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_joint`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_joint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real positive semidefinite Gram on two five-dimensional factors with identity quadratic values on every real product, the sum of the six largest raw eigenvalues is at most (1001 + 60 square root of 2) / 50.

The conditional seventh prefix estimate bounds the operator norm of the tail after the first six modes. Three orthogonal product inputs account for three units of tail trace. The dual estimate for a fourth product input turns the operator bound and the remaining trace into a bound on the sixth prefix.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_seven_conditional`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_joint`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum](RealFiveByFiveTailSpectrum.md)
