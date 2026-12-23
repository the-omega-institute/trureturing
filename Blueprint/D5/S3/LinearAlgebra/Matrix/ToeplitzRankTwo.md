# Three Toeplitz factors in rank two

## Abstract

Every rank-two complex three-by-three matrix is a product of three ordinary Toeplitz matrices.

**Theorem 1.1 (Factorization of every rank-two complex matrix of size three).**

$$\forall (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(3\right), \operatorname{Fin}\left(3\right), \mathbb{C}\right)), ((\operatorname{rank}\left(A\right) = 2) \Rightarrow (\exists (L: \operatorname{Matrix}\left(\operatorname{Fin}\left(3\right), \operatorname{Fin}\left(3\right), \mathbb{C}\right)), (\exists (V: \operatorname{Matrix}\left(\operatorname{Fin}\left(3\right), \operatorname{Fin}\left(3\right), \mathbb{C}\right)), (\exists (R: \operatorname{Matrix}\left(\operatorname{Fin}\left(3\right), \operatorname{Fin}\left(3\right), \mathbb{C}\right)), ((\operatorname{IsOrdinaryToeplitz}\left(L\right)) \land ((\operatorname{IsOrdinaryToeplitz}\left(V\right)) \land ((\operatorname{IsOrdinaryToeplitz}\left(R\right)) \land (A = L \cdot V \cdot R))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzRankTwo.exists_toeplitz_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

Each factor has equal entries at adjacent positions on any diagonal. The product uses ordinary matrix multiplication in the displayed order. Proposition 4.5 of García-Marco, Márquez-Corbella and Seco gives four factors for this rank stratum.

When all four outer rows and columns are nonzero, choose a basis of the two-dimensional row space whose second vector ends with the first coordinate of the first vector. Avoiding specified lines ensures the two coefficients used as divisors are nonzero. The first and last rows of the right factor are these basis vectors. Multiplication by the first two factors forms their prescribed row combinations.

When the first row vanishes, write the remaining rows as u and v. For a cyclic shift C, the residual row v minus q times u minus uC specifies an invertible circulant for some q in {0, 1, 2, 3}, provided the right kernel avoids the Fourier lines. Their three eigenvalue conditions give a nonzero polynomial of degree at most three in q. Conjugating by diag(1, 2, 4) moves any exceptional kernel away from those lines and preserves the Toeplitz diagonal equalities. After right multiplication by the inverse circulant, the residual gives the two overlaps needed for the middle Toeplitz factor. The left factor is the lower shift plus q times its square.

Simultaneous reversal of rows and columns maps Toeplitz factors to Toeplitz factors and keeps their order in the product. It moves a zero last row to the first row. Transposition carries either zero outer column to a zero outer row and reverses factor order. A zero middle row or column is permitted in each applicable branch.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzRankTwo.exists_toeplitz_factorization`
- Dependency: [D5/S3/Quantum/Matrix/Toeplitz/FactorizationRefutation](../../Quantum/Matrix/Toeplitz/FactorizationRefutation.md)
