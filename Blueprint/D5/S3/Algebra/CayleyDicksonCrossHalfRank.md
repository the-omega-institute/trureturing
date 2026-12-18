# Cayley–Dickson Cross-Half Rank

## Abstract

Rank of signed Cayley–Dickson cross-half basis sums over the rationals.

**Definition 1.1 (Conjugation sign).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.conjSign`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.conjSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rational sign is 1 at zero and −1 at every positive index.

**Definition 1.2 (Recursive multiplication sign).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.sign`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.sign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial sign s(0,p,q) is 1. At level n+1, with m = 2ⁿ and c the conjugation sign, the low-low, low-high, high-low and high-high cases are respectively s(n,p,q), s(n,q−m,p), c(q)s(n,p−m,q), and −c(q−m)s(n,q−m,p−m).

**Definition 1.3 (Half index).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.Half`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.Half` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Half(n) is Fin(2ⁿ).

**Definition 1.4 (Full index).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.Index`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.Index` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index(n) is Half(n) ⊕ Half(n).

**Definition 1.5 (Numeric index).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.index`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.index` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A lower index p has value p and an upper index p has value 2ⁿ+p.

**Definition 1.6 (XOR within a half).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorHalf`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorHalf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Bitwise XOR of two elements of Half(n) lies in Half(n).

**Definition 1.7 (XOR permutation).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorPerm`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

XOR translation by any half-index is its own inverse.

**Definition 1.8 (Full XOR).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorIndex`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

XOR the half indices and use the upper half exactly when the input half tags differ.

**Theorem 1.9 (Numeric XOR compatibility).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.index_xor`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonCrossHalfRank.index_xor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two full indices a and b, index(xorIndex(a,b)) equals the numerical XOR of index(a) and index(b).

Reduction modulo and division by 2ⁿ identify the low bits and the half tag in each of the four cases.

**Definition 1.10 (Basis left multiplication matrix).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftBasis`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftBasis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Column p has its sole nonzero entry s(n+1,index(a),index(p)) in the row with numeric index index(a) XOR index(p).

**Definition 1.11 (Cross-half left multiplication matrix).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For i,j in Half(n), add the left multiplication matrices of the lower basis vector i and upper basis vector j.

**Definition 1.12 (Paired column permutation).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.colPerm`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.colPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower column of pair p is p and the upper column is 2ⁿ+(p XOR i XOR j).

**Definition 1.13 (Paired row permutation).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.rowPerm`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.rowPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two rows of pair p are p XOR i and 2ⁿ+(p XOR j).

**Definition 1.14 (First diagonal coefficient).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.pivot`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.pivot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sign of lower i times lower p.

**Definition 1.15 (Upper-right coefficient).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.upperRight`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.upperRight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sign of upper j times upper (p XOR i XOR j).

**Definition 1.16 (Lower-left coefficient).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.lowerLeft`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.lowerLeft` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sign of upper j times lower p.

**Definition 1.17 (Second diagonal coefficient).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.lowerRight`

*Formalization.* `D5/S3/Algebra/CayleyDicksonCrossHalfRank.lowerRight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sign of lower i times upper (p XOR i XOR j).

**Theorem 1.18 (Actual matrix block decomposition).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_submatrix`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_submatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n and i,j in Half(n), the submatrix using the row and column permutations equals the paired diagonal matrix of the four indicated coefficient functions.

Numeric XOR compatibility and cancellation identify the unique contributing entry in each of the four block positions. All off-diagonal entries in the paired coordinates vanish.

**Theorem 1.19 (Cross-half rank formula).**

Lean statement: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n and i,j in Half(n), the rank over ℚ of leftSum(i,j) equals 2ⁿ plus the number of p for which pivot(i,p)·lowerRight(i,j,p) differs from upperRight(i,j,p)·lowerLeft(j,p).

Row and column permutations preserve rank. The recursive signs are nonzero, so the paired diagonal rank theorem applies to the first pivot in every block.

At n=2 the finite determinant test gives rank 8 for all 16 pairs. At n=3, the 42 pairs with distinct nonzero i,j have rank 12, and the remaining 22 have rank 16. The vector e₄−e₁₅ is annihilated by left multiplication by e₁+e₁₀. For the rank-12 operator, its threefold tensor product has rank 12³=1728 and kernel dimension 4096−1728=2368. These finite applications use the actual rational matrix and ordinary tensor products.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.Half`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.Index`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.colPerm`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.conjSign`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.index`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.index_xor`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftBasis`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_submatrix`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.lowerLeft`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.lowerRight`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.pivot`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.rowPerm`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.sign`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.upperRight`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorHalf`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorIndex`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.xorPerm`
- Dependency: [D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank](../LinearAlgebra/Matrix/PairedDiagonalRank.md)
