# RectangleProduct

## Abstract

Split the rows above and below the inserted rectangle. The cross-root Laurent product separates the block's Jacobi–Trudi factor and preserves the external root shifts. The squarefree coefficient comparison gives the multiplicative scalar identity.

Split the rows above and below the inserted rectangle. The cross-root Laurent product separates the block's Jacobi–Trudi factor and preserves the external root shifts. The squarefree coefficient comparison gives the multiplicative scalar identity.

**Theorem 1.1 (sourcePolynomial_add_rectangle).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.sourcePolynomial_add_rectangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.sourcePolynomial_add_rectangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourcePolynomial_add_rectangle (m : Multiplicities k) (i : Fin k) : sourcePolynomial σ (fun j => m j + rectangle i j) = sourcePolynomial σ m * rectangleSchur σ i

**Theorem 1.2 (sourcePolynomial_hasValue).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.sourcePolynomial_hasValue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.sourcePolynomial_hasValue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourcePolynomial_hasValue (m : Multiplicities k) : HasValue (sourcePolynomial σ m) (degree m) (sourceCoefficient m)

**Theorem 1.3 (rectangleProduct_of_polynomial).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.rectangleProduct_of_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.rectangleProduct_of_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rectangleProduct_of_polynomial (m : Multiplicities k) (i : Fin k) (h : let σ := Fin (degree m + degree (rectangle i)) sourcePolynomial σ (fun j => m j + rectangle i j) = sourcePolynomial σ m * sourcePolynomial σ (rectangle i)) : sourceCoefficient (fun j => m j + rectangle i j) = sourceCoefficient m * sourceCoefficient (rectangle i)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.rectangleProduct_of_polynomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.sourcePolynomial_add_rectangle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct.sourcePolynomial_hasValue`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening](PieriStraightening.md)
