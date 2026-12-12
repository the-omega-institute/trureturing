# Sharp sign-free outer-product stability

## Abstract

Quantitative inversion of the finite real quadratic observations used in auxiliary compensation.

**Theorem 1.1 (Sharp distance between sign classes).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sign_stability`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sign_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite real vectors x and y, put a = ∑ xᵢ², b = ∑ yᵢ², and c = ∑ xᵢyᵢ. The squared Frobenius discrepancy D between their outer products equals a² + b² − 2c². The smaller squared distance between opposite sign choices is a + b − 2|c|.

Twice D minus the square of that distance is (a − b)² + 4|c|(a + b − 2|c|). Both terms are nonnegative. Consequently a Frobenius error bound α gives a nearest-sign Euclidean distance bound 2^(1/4)√α. This is the finite block inversion estimate used downstream of the RH-labelled native quadratic observations.

**Theorem 1.2 (The zero-error sign fibre).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.eq_or_eq_neg_of_outer_eq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.eq_or_eq_neg_of_outer_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identical outer products give D = 0. The smaller squared sign distance is then zero, so each coordinate agrees with the selected common sign.

**Theorem 1.3 (Optimality of the constant two).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sharp_constant`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sharp_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the coordinate vectors (1, 0) and (0, 1), the smaller squared distance and the squared Frobenius discrepancy both equal two. The proposed uniform inequality therefore requires its coefficient to be at least two.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.eq_or_eq_neg_of_outer_eq`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sharp_constant`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sign_stability`
