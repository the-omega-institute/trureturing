# The crossed-Heinz parameter sets

## Abstract

Crossed-Heinz weak log-majorization

**Definition 1.1 (Universal prefix products).**

Lean statement: `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.UniversalWeakLog`

*Formalization.* `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.UniversalWeakLog` (`✓ std3`).

*Citation.* Mohammad Sababheh; Jean-Christophe Bourin (2026). *Crossed-Heinz Inequalities*. DOI: [10.48550/arXiv.2610.04567](https://doi.org/10.48550/arXiv.2610.04567). URL: <https://arxiv.org/abs/2610.04567v2>.

*Commentary.*

At fixed dimension and exponent, take every pair of complex positive semidefinite matrices and every nonempty prefix through the full dimension. The product of that prefix of decreasing singular values for the crossed sum is at most the corresponding product for A+B.

**Theorem 1.2 (The complete classification).**

Lean statement: `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.classify`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.classify` (`✓ std3`). ∎

*Resolves.* `Problems/sababheh-bourin-2026-crossed-heinz-question-2-5` (proved) by `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.classify`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sababheh-bourin-2026-crossed-heinz-question-2-5","declaration_gid":"D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.classify","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Sababheh; Jean-Christophe Bourin (2026). *Crossed-Heinz Inequalities*. DOI: [10.48550/arXiv.2610.04567](https://doi.org/10.48550/arXiv.2610.04567). URL: <https://arxiv.org/abs/2610.04567v2>.

*Commentary.*

For every integer n at least two and every real t strictly between zero and one, the following universal comparison holds exactly when n equals two or t equals one half. For every pair of complex positive semidefinite n-by-n matrices A and B and every integer k from one through n, the product of the k largest singular values of the crossed sum A to the power t times B to the power (1-t) plus B to the power t times A to the power (1-t) is at most the product of the k largest singular values of A+B. This answers Sababheh and Bourin Question 2.5.

In order two, the spectral overlap expresses the determinant of the crossed sum as an interpolation of two commuting determinants minus a nonnegative correction. Scalar Young bounds the interpolant by the determinant of the sum. A bound on the product of the spectral differences controls the correction by the same determinant. The Tian–Xu contraction argument supplies the first prefix. The midpoint uses the two Loewner bounds by the sum and Horn's multiplicative singular-value inequality.

For every exponent outside the midpoint in the open unit interval, a bordered order-three construction reduces the scaled determinants to a quadratic form in order two through the adjugate. Unequal scales on two rank-one matrices give a strict excess for that exponent. A positive diagonal perturbation and a sufficiently small positive lift parameter preserve the excess. Adding zero blocks preserves the violated third prefix in every larger dimension.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.UniversalWeakLog`
- Truth anchor: `D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.classify`
- Dependency: [D5/S3/Quantum/Schatten/CrossedHeinzDeterminant](CrossedHeinzDeterminant.md)
- Dependency: [D5/S3/Quantum/Schatten/DiagonalSingularValues](DiagonalSingularValues.md)
- Dependency: [D5/S3/Quantum/Schatten/ProductLogMajorization](ProductLogMajorization.md)
