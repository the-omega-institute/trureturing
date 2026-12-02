# Eigenvector weights from principal minors

## Abstract

A deleted principal minor recovers the weight of an eigenvector coordinate.

**Theorem 1.1 (The deleted principal minor at a simple eigenvalue).**

Lean statement: `D5/S3/HilbertOperators/PrincipalMinorSpectralReadout.charpoly_delete_eval_at_simple_eigenvalue`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/PrincipalMinorSpectralReadout.charpoly_delete_eval_at_simple_eigenvalue` (`✓ std3`). ∎

*Citation.* Peter B. Denton, Stephen J. Parke, Terence Tao, and Xining Zhang (2022). *Eigenvectors from eigenvalues: A survey of a basic identity in linear algebra*. DOI: [10.1090/bull/1722](https://doi.org/10.1090/bull/1722). URL: <https://arxiv.org/abs/1908.03795>.

*Commentary.*

Let H be a complex Hermitian matrix indexed by Fin(n+1) and let p be its characteristic polynomial. Choose an index k such that the eigenvalue x at k differs from every other indexed eigenvalue. Let u be the associated unit vector in the orthonormal eigenbasis. For every coordinate i, let dᵢ be the characteristic polynomial of H with row and column i deleted.

The derivative p′(x) is nonzero and dᵢ(x) equals p′(x) times the squared modulus of the coordinate uᵢ. Thus the ratio dᵢ(x)/p′(x) recovers that weight, including when the weight vanishes.

In the orthonormal eigenbasis, the adjugate of xI−H is diagonal. All entries except the k-th vanish. The k-th entry is the product of the other spectral differences, which is p′(x). Conjugation transports the adjugate to the original basis. Its i-th diagonal entry is the principal cofactor and hence dᵢ(x).

## References

- Truth anchor: `D5/S3/HilbertOperators/PrincipalMinorSpectralReadout.charpoly_delete_eval_at_simple_eigenvalue`
