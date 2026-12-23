# Knot deletion and consecutive divided differences

## Abstract

Deleting knots acts on consecutive divided differences by a matrix with nonnegative minors.

For natural m, a window consists of m+1 consecutive knots in a strictly increasing finite real grid. Write L(x,y) for the matrix of divided differences on the windows of grid x for a family of samples y. Write TN for the property that every square minor with increasing row and column indices has nonnegative determinant.

**Theorem 1.1 (A deletion preserves nonnegative minors).**

$$\operatorname{TN}\left(B\right)\implies\operatorname{TN}\left(DB\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/KnotDeletion.deletionMatrix_mul_hasNonnegativeMinors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a knot erased from a strictly increasing grid, D is its deletion matrix. Each row has nonnegative weights on at most two consecutive old windows. Expanding a minor of DB in its rows, repeated old rows give zero. Any distinct old rows with a nonzero coefficient are in increasing order, so their ordered minor of B is nonnegative.

**Theorem 1.2 (A deletion acts on consecutive divided differences).**

$$\operatorname{L}\left(x\circ e, y\circ e\right)=D\operatorname{L}\left(x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/KnotDeletion.consecutive_delete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any family of samples on x, restriction along the skip map e deletes one knot. Comparing barycentric denominators on the union of the two neighboring windows expresses the new difference as their weighted sum.

**Theorem 1.3 (An increasing subsequence has a change matrix with nonnegative minors).**

$$\exists A,\operatorname{TN}\left(A\right)\land\forall y,\operatorname{L}\left(x\circ e, y\circ e\right)=A\operatorname{L}\left(x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/KnotDeletion.exists_subsequenceMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural m,n,l and any strictly increasing embedding e from the indices of the m+l retained knots into a strictly increasing grid of m+n knots, there is a single l-by-n matrix A that works for every family of samples. Compose the matrices for omitted knots to obtain A.

**Theorem 1.4 (The regularly spaced change matrix consists of digit coefficients).**

$$b^{m}A_{i,j}=\operatorname{c}\left(b, m, b(i+m)-(j+m)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/KnotDeletion.exists_regularGridMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural m,n,l and positive natural b, suppose that every multiple bk with 0 ≤ k < m+l lies in the unit grid of size m+n. There is a single change matrix A with nonnegative ordered minors taking consecutive divided differences from the unit grid to the multiple-of-b grid for every sample family. For i in Fin l and j in Fin n its scaled entries are the signed-index digit coefficients c in the display.

**Theorem 1.5 (Total nonnegativity of the determining matrix).**

$$b>0\implies\operatorname{TN}\left(U\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/KnotDeletion.determiningMatrix_isTotallyNonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural b,m,r with b positive, U is a positively scaled ordered submatrix of the regular-grid change matrix. Its rows select step-b window endpoints and its columns select unit window endpoints whose difference is the signed exponent defining the determining matrix.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/KnotDeletion.consecutive_delete`
- Truth anchor: `D5/S3/Combinatorics/Veronese/KnotDeletion.deletionMatrix_mul_hasNonnegativeMinors`
- Truth anchor: `D5/S3/Combinatorics/Veronese/KnotDeletion.determiningMatrix_isTotallyNonneg`
- Truth anchor: `D5/S3/Combinatorics/Veronese/KnotDeletion.exists_regularGridMatrix`
- Truth anchor: `D5/S3/Combinatorics/Veronese/KnotDeletion.exists_subsequenceMatrix`
- Dependency: [D5/S3/Combinatorics/Veronese/CoefficientMatrix](CoefficientMatrix.md)
