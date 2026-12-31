# Every order-four boundary point satisfying the naive equations is orthostochastic

## Abstract

ChenDeyNaiveEquationsFourBoundary

This proves the entire zero-entry part of the real nonnegative four-dimensional question of Chen and Dey, using the actual predicates of ChenDeyNaiveEquationsFive. The positive interior is not asserted by this Lean module.

**Theorem 1.1 (Singleton-column completion).**

$$\forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(4\right), \operatorname{Fin}\left(4\right), \mathbb{R}\right)), (B \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(4\right)\right)) \Rightarrow ((B\left(1, 0\right) = 1) \Rightarrow ((\operatorname{RowNaive}\left(B, 2, 3\right)) \Rightarrow (\operatorname{IsOrthostochastic}\left(B\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.supportOneFirstColumn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The first column has its unit supported entry in row 1. The two remaining signed rows supplied by the actual row-naive equation, together with the supported row, extend to an orthonormal basis. Column sums force the missing squares.

**Theorem 1.2 (Two-entry column compression).**

$$\forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(4\right), \operatorname{Fin}\left(4\right), \mathbb{R}\right)), (B \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(4\right)\right)) \Rightarrow ((B\left(2, 0\right) = 0) \Rightarrow ((B\left(3, 0\right) = 0) \Rightarrow ((\forall (j: \operatorname{Fin}\left(4\right)), (0 < j) \Rightarrow (\operatorname{ColumnNaive}\left(B, 0, j\right))) \Rightarrow ((\operatorname{RowNaive}\left(B, 2, 3\right)) \Rightarrow (\operatorname{IsOrthostochastic}\left(B\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.supportTwoFirstColumn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Actual column-naive equations force proportionality of the two supported coordinates. Compress them to a doubly stochastic matrix with an isolated unit row, apply singleton completion, and expand by an explicit orthogonal two-coordinate rotation.

**Theorem 1.3 (Three-entry column Gram completion).**

$$\forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(4\right), \operatorname{Fin}\left(4\right), \mathbb{R}\right)), (B \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(4\right)\right)) \Rightarrow ((B\left(0, 0\right) = 0) \Rightarrow ((\forall (i: \operatorname{Fin}\left(4\right)), (i \ne 0) \Rightarrow (0 < B\left(i, 0\right))) \Rightarrow ((\forall (j: \operatorname{Fin}\left(4\right)), (0 < j) \Rightarrow (\operatorname{ColumnNaive}\left(B, 0, j\right))) \Rightarrow (\operatorname{IsOrthostochastic}\left(B\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.supportThreeFirstColumn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Use the actual column-naive signs against the first column. The residual symmetric three-by-three Gram matrix has zero diagonal and annihilates a strictly positive vector, hence vanishes. Extend the three actual orthonormal rows to an orthonormal basis; the missing row squares follow from the column sums.

**Theorem 1.4 (Entire zero-entry boundary).**

$$\forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(4\right), \operatorname{Fin}\left(4\right), \mathbb{R}\right)), (B \in \operatorname{doublyStochastic}\left(\mathbb{R}, \operatorname{Fin}\left(4\right)\right)) \Rightarrow ((\operatorname{SatisfiesNaive}\left(B\right)) \Rightarrow ((\exists (i: \operatorname{Fin}\left(4\right)), \exists (j: \operatorname{Fin}\left(4\right)), B\left(i, j\right) = 0) \Rightarrow (\operatorname{IsOrthostochastic}\left(B\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Use row and column permutations to reduce a zero-bearing column to one of three support sizes. A finite kernel-decided support classification handles the relabeling, and the three actual completion lemmas produce a real orthogonal matrix whose entrywise squares are the given matrix.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.boundary`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.supportOneFirstColumn`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.supportThreeFirstColumn`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.supportTwoFirstColumn`
- Dependency: [D5/S3/Quantum/Matrix/ChenDeyNaiveEquationsFive](../ChenDeyNaiveEquationsFive.md)
