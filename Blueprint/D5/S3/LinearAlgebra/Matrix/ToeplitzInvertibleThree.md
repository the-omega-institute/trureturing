# Three invertible Toeplitz factors

## Abstract

Every invertible complex three-by-three matrix is an ordered product of three invertible ordinary Toeplitz matrices.

**Theorem 1.1 (Invertible factors in the original order).**

$$\forall (A: \mathbb{C}^{3\times3}), ((\operatorname{\mathit{IsUnit}}\left(A\right)) \Rightarrow (\exists (L,T,H: \mathbb{C}^{3\times3}), ((\operatorname{\mathit{IsOrdinaryToeplitz}}\left(L\right)) \land ((\operatorname{\mathit{IsOrdinaryToeplitz}}\left(T\right)) \land ((\operatorname{\mathit{IsOrdinaryToeplitz}}\left(H\right)) \land ((\operatorname{\mathit{IsUnit}}\left(L\right)) \land ((\operatorname{\mathit{IsUnit}}\left(T\right)) \land ((\operatorname{\mathit{IsUnit}}\left(H\right)) \land (A = L \cdot T \cdot H)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree.exists_invertible_toeplitz_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

A scalar matrix factors as the identity, the matrix itself, and the identity. For a nonscalar matrix, subtract its right multiplication by one weighted cyclic shift from its left multiplication by another. The determinant of the displacement is bilinear in the two shift weights. The proof chooses weights that make it vanish and uses simultaneous reversal of rows and columns in the constant nonzero case. On the equal-weight branch, it excludes finitely many exceptional cube roots.

The spectral tests permit invertible outer Toeplitz factors from the column space and the normalized bottom rows of the displacement. Four interior entries recover the middle Toeplitz factor. It is invertible because the input and the two outer factors are invertible. Simultaneous reversal preserves Toeplitzness, invertibility, and factor order.

**Theorem 1.2 (The rank-three branch in list order).**

$$\forall (A: \mathbb{C}^{3\times3}), ((\operatorname{\mathit{rank}}\left(A\right) = 3) \Rightarrow (\exists (F: \operatorname{\mathit{Fin}}\left(3\right) \to \mathbb{C}^{3\times3}), ((\forall (i: \operatorname{\mathit{Fin}}\left(3\right)), (\operatorname{\mathit{IsOrdinaryToeplitz}}\left(F\left(i\right)\right))) \land ((\forall (i: \operatorname{\mathit{Fin}}\left(3\right)), (\operatorname{\mathit{IsUnit}}\left(F\left(i\right)\right))) \land (A = \operatorname{\mathit{prod}}\left(\operatorname{\mathit{ofFn}}\left(F\right)\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree.exists_ordered_toeplitz_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

Rank three is equivalent to invertibility for these square matrices. The list contains the left, middle, and right factors in that order. All three are ordinary Toeplitz and invertible.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree.exists_invertible_toeplitz_factorization`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree.exists_ordered_toeplitz_product`
- Dependency: [D5/S3/Quantum/Matrix/Toeplitz/FactorizationRefutation](../../Quantum/Matrix/Toeplitz/FactorizationRefutation.md)
