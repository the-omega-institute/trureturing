# Protected copositive and matrix factorization interfaces

## Abstract

RationalCPOrderSixProtected

The complete order-six arithmetic obstruction is attached to the protected Copositive predicate and actual finite matrices. The literal matrix is positive definite, strictly positive and has an ordinary real nonnegative factor, but no finite rational nonnegative factor.

**Theorem 1.1 (Actual protected COP predicate).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_copositive`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_copositive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact matrix satisfies the protected symmetric nonnegative orthant definition.

**Theorem 1.2 (Actual real matrix factor).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_real_factor`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_real_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal matrix is B times its transpose for an entrywise nonnegative real matrix with twelve columns.

**Theorem 1.3 (No rational matrix factor).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_no_rational_factor`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_no_rational_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual rational matrix cannot equal B times its transpose for any finite-width entrywise nonnegative rational matrix.

**Theorem 1.4 (Strictly positive integer entries).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_entry_pos`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_entry_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All thirty-six literal entries are positive.

**Theorem 1.5 (Zero exposed pairing).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_exposure`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_exposure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual COP matrix has exactly zero pairing with the literal real matrix.

**Theorem 1.6 (Nontrivial exposure).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.exposure_nonzero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.exposure_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected exposed copositive matrix is nonzero.

**Theorem 1.7 (Exact verified inverse).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.inverse_identity`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.inverse_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit rational inverse is attached to the actual real matrix.

**Theorem 1.8 (Actual positive definiteness).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal real matrix is positive definite, hence has rank six.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_no_rational_factor`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.actual_real_factor`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.exposure_nonzero`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.inverse_identity`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_copositive`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.protected_exposure`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_entry_pos`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSixProtected.witness_posDef`
- Dependency: [D5/S3/LinearAlgebra/Copositive](Copositive.md)
- Dependency: [D5/S3/LinearAlgebra/RationalCPOrderSix](RationalCPOrderSix.md)
