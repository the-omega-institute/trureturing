# Dilation on the full coefficient matrix

## Abstract

Polynomial dilation gives the characteristic polynomial of the full Veronese coefficient matrix.

Let C be the full determining matrix on n positive indices for base b ≥ 1 and digit polynomial exponent n+1. Let P_j(t) be the polynomial binomial(t+n−j,n) for j=1,…,n. Its values at nonnegative integer t give the coefficients of X^j/(1−X)^(n+1). These polynomials vanish at zero, and the values at 1,…,n form a unit triangular evaluation matrix.

**Theorem 1.1 (Characteristic polynomial of the full matrix).**

$$\operatorname{charpoly}\left(C\right)=\prod_{j=1}^{n} (X-b^{j})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/Dilation.determiningMatrix_zero_charpoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Selecting every bth coefficient of the generating functions represents dilation t ↦ bt in the basis of the P_j. The coefficient formula uses the identity 1−X^b = (1−X)(1+X+⋯+X^(b−1)). In the monomial basis the same operator is diagonal with entries b through b^n.

**Theorem 1.2 (Determinant of the full matrix).**

$$\operatorname{det}\left(C\right)=\prod_{j=1}^{n} b^{j}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/Dilation.determiningMatrix_zero_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The change to the monomial basis preserves the determinant, which is the product of the positive diagonal factors for every b ≥ 1, including the empty product when n=0.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/Dilation.determiningMatrix_zero_charpoly`
- Truth anchor: `D5/S3/Combinatorics/Veronese/Dilation.determiningMatrix_zero_det`
- Dependency: [D5/S3/Combinatorics/Veronese/CoefficientMatrix](CoefficientMatrix.md)
