# The null mode of the dyadic cell operator

## Abstract

The dyadic cell matrix minus the identity has one null direction precisely in sizes one modulo four.

**Definition 1.1 (The geometric cell action).**

Lean statement: `D5/S3/Weil/TestFunctions/DyadicCellKernel.dyadicToeplitz`

*Formalization.* `D5/S3/Weil/TestFunctions/DyadicCellKernel.dyadicToeplitz` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real q, a natural cell count N and a real sequence x, dyadicToeplitz at natural row i sums q to the power |i − j| times x(j) over the columns 0 ≤ j < N. The sum is zero for N = 0. On the first N rows the matrix has unit diagonal, and its fixed vectors are the null vectors of the matrix minus the identity. For q equal to the reciprocal of square root two, the entries are dyadic correlation weights between equally spaced logarithmic source cells.

**Definition 1.2 (The normalized mode).**

Lean statement: `D5/S3/Weil/TestFunctions/DyadicCellKernel.mode`

*Formalization.* `D5/S3/Weil/TestFunctions/DyadicCellKernel.mode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real q and a natural index i, mode takes the entry indexed by the remainder of i modulo eight in the list 1, q, 0, −q, −1, −q, 0, q, starting at index zero. When q squared is one half, this sequence solves the recurrence x(i+2) = 2q x(i+1) − x(i).

**Theorem 1.3 (Complete classification in every cell count).**

$$\forall q \in \mathbb{R},\; q^{2} = \frac{1}{2} \Rightarrow \left(\forall N \in \mathbb{N}, x \in \mathbb{N} \to \mathbb{R},\; \left(\forall i \in \mathbb{N},\; i < N \Rightarrow \operatorname{dyadicToeplitz}\left(q, N, x, i\right) = x\left(i\right)\right) \Leftrightarrow \left(\exists a \in \mathbb{R},\; \left(a = 0 \lor N \bmod 4 = 1\right) \land \left(\forall i \in \mathbb{N},\; i < N \Rightarrow x\left(i\right) = a \cdot \operatorname{mode}\left(q, i\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/TestFunctions/DyadicCellKernel.dyadic_cell_kernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both signs of q are allowed. All natural cell counts are included, and the coordinates with indices at least N are arbitrary.

For N at least two, subtracting q times the adjacent row leaves a single endpoint coefficient. The interior combination has coefficients −q, 1 + q² and −q. The resulting tridiagonal matrix is strictly diagonally dominant. Applied to the residual of the original matrix equations, this gives the converse from the two endpoint equations and the interior recurrence. Induction fixes the whole prefix from the first coordinate. The last endpoint equation permits a nonzero first coordinate exactly when N is one modulo four.

The empty prefix has only the zero vector, and the one-cell matrix is the identity. In five cells the null direction has entries 1, q, 0, −q and −1.

The geometric matrix belongs to classical Kac–Murdock–Szego theory. The matrix inverse and related spectral background are described in Nick Higham, What Is the Kac–Murdock–Szego Matrix?, https://nhigham.com/2021/07/06/what-is-the-kac-murdock-szego-matrix/.

## References

- Truth anchor: `D5/S3/Weil/TestFunctions/DyadicCellKernel.dyadicToeplitz`
- Truth anchor: `D5/S3/Weil/TestFunctions/DyadicCellKernel.dyadic_cell_kernel_iff`
- Truth anchor: `D5/S3/Weil/TestFunctions/DyadicCellKernel.mode`
