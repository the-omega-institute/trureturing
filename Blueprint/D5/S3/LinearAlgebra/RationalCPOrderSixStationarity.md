# Six-dimensional simplex stationarity

## Abstract

RationalCPOrderSixStationarity

The actual quadratic form of a real symmetric six-by-six matrix attains its minimum on the nonnegative unit simplex. Coordinate derivatives force the exact stationarity equations on every positive support; normalization preserves the quadratic form up to a positive square.

**Theorem 1.1 (Exact quadratic expansion).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_add_smul`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_add_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetric matrix quadratic form expands along arbitrary real increments.

**Theorem 1.2 (Compact actual simplex).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.simplex_compact`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.simplex_compact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual nonnegative unit simplex is a compact closed subset of the coordinate cube.

**Theorem 1.3 (Quadratic minimum exists).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.exists_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.exists_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any real six-by-six matrix quadratic form attains its minimum on the simplex.

**Theorem 1.4 (Stationary positive coordinates).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.row_eq_of_min`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.row_eq_of_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a symmetric quadratic minimum, feasible two-coordinate directions give equal row actions.

**Theorem 1.5 (Exact positive-support stationarity).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.stationary_of_min`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.stationary_of_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive coordinate has row action equal to the quadratic minimum.

**Theorem 1.6 (Exact homogeneous normalization).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_normalize`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_normalize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalizing by any nonzero real scalar rescales the form by its squared reciprocal.

**Theorem 1.7 (Nonzero nonnegative normalization).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.normalized_simplex`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.normalized_simplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonzero nonnegative real six-vector normalizes to the actual simplex.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.exists_minimum`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.normalized_simplex`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_add_smul`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_normalize`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.row_eq_of_min`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.simplex_compact`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.stationary_of_min`
