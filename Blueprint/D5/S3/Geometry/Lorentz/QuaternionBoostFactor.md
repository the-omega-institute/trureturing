# Ordered quaternion filter factorization

## Abstract

Ordered quaternion filtering separates the polar parameter from the outgoing parameter.

**Definition 1.1 (Unnormalized quaternion filter).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.filter`

*Formalization.* `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.filter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For quaternions axis, w and q, the filter maps q to q − w q axis.

**Theorem 1.2 (Polar factorization).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When axis squared equals −1 and c = 1 − w₁ w₂ is nonzero, applying the w₂ filter and then the w₁ filter equals applying the c⁻¹(w₁+w₂) filter followed by left multiplication by c.

**Theorem 1.3 (Squared-norm balance).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_norm_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_norm_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For pure imaginary w₁ and w₂, the squared norm of 1 − w₁ w₂ minus the squared norm of w₁+w₂ equals the product of the individual squared-norm deficits.

**Theorem 1.4 (Strict polar parameter).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_polar_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_polar_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For pure imaginary inputs with both squared norms below one, c is nonzero and the polar parameter m = c⁻¹(w₁+w₂) is pure imaginary with squared norm below one. The squared norm of c times the deficit of m equals the product of the input deficits.

**Theorem 1.5 (Conjugated parameter).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.outgoing_half_velocity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.outgoing_half_velocity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero c = 1 − w₁ w₂, conjugating c⁻¹(w₁+w₂) by c yields (w₁+w₂)c⁻¹.

**Theorem 1.6 (Outgoing factorization).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_outgoing_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_outgoing_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When axis squared equals −1 and c = 1 − w₁ w₂ is nonzero, the same ordered composition equals left multiplication by c followed by the (w₁+w₂)c⁻¹ filter.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.filter`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_factors`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_norm_balance`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_outgoing_factor`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.ordered_polar_factor`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBoostFactor.outgoing_half_velocity`
