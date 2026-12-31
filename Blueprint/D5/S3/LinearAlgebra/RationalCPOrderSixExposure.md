# Actual copositive exposure and arc closure

## Abstract

RationalCPOrderSixExposure

The finite stationary certificates are consumed by actual quadratic minima and real support masks. The explicit symmetric matrix is copositive, and every nonnegative zero is supported in a consecutive cyclic four-row arc.

**Theorem 1.1 (Actual support mask).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.mask_exists`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.mask_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every real six-vector has an exact mask of its positive coordinates.

**Theorem 1.2 (Actual stationary linear system).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.row_system`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.row_system` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The certificate coefficient matrix represents the actual support-constrained stationary equations.

**Theorem 1.3 (Exact stationary certificate evaluation).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.certificate_value`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.certificate_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite rational-pair elimination is attached to an arbitrary actual real stationary vector.

**Theorem 1.4 (Nonnegative stationary value and zero arc).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.stationary_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.stationary_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every feasible stationary multiplier is nonnegative; a zero value forces a consecutive arc.

**Theorem 1.5 (Complete actual copositivity).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.copositive`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.copositive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit six-by-six matrix is nonnegative on every real nonnegative vector.

**Theorem 1.6 (Every actual nonnegative zero lies on an arc).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.arc_of_zero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.arc_of_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero-support classification holds for every nonnegative vector, without assuming a factorization.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.arc_of_zero`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.certificate_value`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.copositive`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.mask_exists`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.row_system`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixExposure.stationary_certificate`
- Dependency: [D5/S3/LinearAlgebra/RationalCPOrderSixData](RationalCPOrderSixData.md)
- Dependency: [D5/S3/LinearAlgebra/RationalCPOrderSixStationarity](RationalCPOrderSixStationarity.md)
