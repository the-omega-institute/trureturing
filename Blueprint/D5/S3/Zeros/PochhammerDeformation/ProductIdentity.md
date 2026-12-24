# Weighted Pochhammer Product

## Abstract

Weighted Pochhammer Product

**Definition 1.1 (Derivative product weight).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.weight`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The kth weight is the reciprocal of k! times the rising Pochhammer factor (a)_k.

**Definition 1.2 (Weighted derivative product).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.star`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.star` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum runs through the degree of Q. Its kth summand is the weight times [X(1+X)]^k times the kth derivatives of P and Q.

**Theorem 1.3 (Truncation at the smaller degree).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.star_eq_sum_min`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.star_eq_sum_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derivatives vanish above their polynomial degree, so the sum stops at min(deg P, deg Q).

**Theorem 1.4 (Product identity).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.lOp_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.lOp_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0 the transform of f*g is star applied to the two transforms. Polynomial induction on f reduces the proof to constants, addition, and multiplication by X. The frozen linear-factor identity gives the transform recurrence for multiplication by X. Telescoping the weighted derivative sum gives the corresponding recurrence for star.

## References

- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.lOp_mul`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.star`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.star_eq_sum_min`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/ProductIdentity.weight`
- Dependency: [D5/S3/Zeros/PochhammerDeformation/LinearFactor](LinearFactor.md)
