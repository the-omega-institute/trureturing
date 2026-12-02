# Refutation of the printed Perron coordinate mean bound

## Abstract

Paths of growing diameter refute the printed distance Perron bound with denominator n.

**Definition 1.1 (Nonnegative unit Perron eigenvector).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.IsUnitPerron`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.IsUnitPerron` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

CographDistanceCotree.distanceMatrix takes any simple graph on its original vertex type and casts each native graph distance to a real entry. For connected graphs these are shortest-path edge counts. The vector has nonnegative entries and unit squared norm. It solves the real matrix eigenvector equation with a nonnegative real eigenvalue equal to the spectral radius of the complexified distance matrix.

**Definition 1.2 (The printed diameter bound).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.claim`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.claim` (`✓ std3`).

*Citation.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

The unnumbered problem in §2.3, p. 6 of arXiv:2307.04740v1, divides the coordinate sum S by the order n. A single real-valued function f of natural diameters must tend to zero and satisfy S/n ≥ (1 + f(d))/√2 for every finite connected simple graph of positive diameter d and every nonnegative unit distance Perron vector. The claim allows either sign for f.

**Theorem 1.3 (Paths refute the printed diameter bound).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result` (`✓ std3`). ∎

*Resolves.* `Problems/dudarov-et-al-2023-perron-diameter-normalization` (refuted) by `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dudarov-et-al-2023-perron-diameter-normalization","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

The path on d + 1 vertices has diameter d. Its distance matrix has strictly positive off-diagonal entries, so Perron–Frobenius gives a positive eigenvector at the spectral radius. Scale it to unit Euclidean norm. Cauchy–Schwarz gives S/n ≤ 1/√n, which tends to zero along these paths. The proposed lower bound tends to 1/√2 for any f tending to zero.

For the path on m + 2 vertices, GraphDistance.pathGraph_dist gives the distance m + 1 between the endpoints, so the diameter is at least m + 1. Choose the path large enough that f(d) > −1/2 and n ≥ 16. Then S/n ≤ 1/4 and (1 + f(d))/√2 > 1/4.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.IsUnitPerron`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.claim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result`
- Dependency: [D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance](../../Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CographDistanceCotree](../CographDistanceCotree.md)
