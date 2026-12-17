# E8 root moments and contraction energies

## Abstract

Polarized root moments and matrix contractions for the E8 root system.

The existing doubled integral E8 enumeration realizes the 240 norm-two roots in eight-dimensional Euclidean space. The second and fourth coordinate tensors give multilinear identities for arbitrary real vectors and exact matrix trace formulas.

**Theorem 1.1 (Bilinear root moment).**

Lean statement: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_second_moment_polarized`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_second_moment_polarized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary real ambient vectors u and v, the sum over all 240 roots of the products of the two inner products is 60 times the inner product of u with v.

**Theorem 1.2 (Polarized fourth root moment).**

Lean statement: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_fourth_moment_polarized`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_fourth_moment_polarized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For four arbitrary real ambient vectors, the sum of the products of their four root inner products is 12 times the sum of the three pairwise inner-product contractions. The diagonal specialization is 36 times the fourth power of the vector norm.

**Theorem 1.3 (Trace from root quadratic values).**

Lean statement: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_mean`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root sum of the quadratic values of any real eight by eight matrix is 60 times its trace.

**Theorem 1.4 (Bilinear matrix root moment).**

Lean statement: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_moment`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two real matrices M and N, the sum of products of their root quadratic values is 12 times the sum of the product of their traces, their entrywise contraction, and the trace of their product.

**Theorem 1.5 (Second moment of a symmetric matrix).**

Lean statement: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_square_moment`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_square_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any symmetric real eight by eight matrix M, the root sum of squared quadratic values is 12 times the sum of the squared trace and twice tr(M*M).

**Theorem 1.6 (Centered contraction-energy variance).**

Lean statement: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_variance_eleven`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_variance_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When a symmetric operator M has trace 44, the root sum of squared deviations of its quadratic values from 11 equals 24 times the difference between tr(M*M) and 242. For an exterior four-form of squared norm 11 on an eight-dimensional Euclidean space the contraction Gram operator has trace 44. To apply the identity to a centered Q9 cut one must identify its sum-zero hyperplane and root set isometrically with the E8 model and verify the contraction correspondence. The theorem provides the matrix variance identity.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_fourth_moment_polarized`
- Truth anchor: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_mean`
- Truth anchor: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_moment`
- Truth anchor: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_square_moment`
- Truth anchor: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_variance_eleven`
- Truth anchor: `D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_second_moment_polarized`
