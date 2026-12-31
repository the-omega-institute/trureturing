# Order-six rational complete-positivity obstruction

## Abstract

RationalCPOrderSix

The explicit six-by-six positive integer matrix has a real nonnegative Gram factor. Every finite rational nonnegative Gram factorization would yield a signed twisted matrix annihilating both kernel columns, yet its opposite coefficient is irrational. No width or minimality assumption is imposed.

**Theorem 1.1 (Actual signed zero-arc kernel).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSix.zero_arc_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSix.zero_arc_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The local Gram identity forces both real lifted kernel equations for every zero factor.

**Theorem 1.2 (Actual real nonnegative Gram factor).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSix.realGram_exists`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSix.realGram_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal matrix has a twelve-column ordinary real nonnegative factor.

**Theorem 1.3 (Exact zero copositive pairing).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSix.exposure`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSix.exposure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal rational matrix has zero pairing with the actual copositive matrix.

**Theorem 1.4 (Every factor is an exposed zero).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSix.gram_exposure_atoms`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSix.gram_exposure_atoms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any finite nonnegative real Gram factorization forces each individual factor into the copositive zero set.

**Theorem 1.5 (Unrestricted finite rational obstruction).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSix.no_rational_gram`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSix.no_rational_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No arbitrary finite-index nonnegative rational Gram factorization exists.

**Theorem 1.6 (No rational factor of any width).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderSix.rational_nonfactorization`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderSix.rational_nonfactorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal order-six matrix is not the nonnegative rational Gram of any finite number of columns.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSix.exposure`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSix.gram_exposure_atoms`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSix.no_rational_gram`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSix.rational_nonfactorization`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSix.realGram_exists`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderSix.zero_arc_kernel`
- Dependency: [D5/S3/LinearAlgebra/RationalCPOrderSixExposure](RationalCPOrderSixExposure.md)
