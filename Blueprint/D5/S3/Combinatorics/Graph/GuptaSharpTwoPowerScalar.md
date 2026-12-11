# Scalar Fourier tests on pairs of frequencies

## Abstract

Scalar Fourier tests on pairs of frequencies.

**Definition 1.1 (Transform of a step set).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.stepTransform`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.stepTransform` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Sum the half-order character with the negative exponent over the step set, with no normalization factor.

**Definition 1.2 (Cross coefficient within a half-frequency).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.withinStep`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.withinStep` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Add the sum-kernel coefficient to the difference-kernel coefficient when the half-frequency is self-inverse.

**Definition 1.3 (Scalar tests).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.PassesScalarTests`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.PassesScalarTests` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

At a nonself-inverse half-frequency with a nonzero sum coefficient, the two same-parity coefficients and the difference coefficient vanish. Otherwise write z for the full positive root raised to the canonical half-index and multiplied by the within-frequency cross coefficient. Either the two same-parity coefficients agree and the imaginary part of z vanishes, or their sum and the real part of z vanish.

**Theorem 1.4 (Scalar tests characterize sparsity).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.sparseColumns_iff_scalarTests`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.sparseColumns_iff_scalarTests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

For a nonself-inverse half-frequency the sum kernel transfers a character to its negated full frequency. At each half-frequency the two lifts differ by half the full order. Sparsity of both columns yields the scalar tests, and the tests give sparsity in each column, including zero columns.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.PassesScalarTests`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.sparseColumns_iff_scalarTests`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.stepTransform`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerScalar.withinStep`
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPowerParity](GuptaSharpTwoPowerParity.md)
