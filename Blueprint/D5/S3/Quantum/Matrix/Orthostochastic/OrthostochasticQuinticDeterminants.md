# Orthostochastic quintic determinants

## Abstract

OrthostochasticQuinticDeterminants

**Theorem 1.1 (Exact homogeneous determinant formula).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.homogeneous_determinant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.homogeneous_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The displayed three-row polynomial is a quintic with no projective-coordinate division. Its determinant formula holds for every real homogenizing coordinate, including zero.

**Theorem 1.2 (Literal cross-product rows give a rank-two cofactor factorization).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.crossed_row_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.crossed_row_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two complementary pairs of real three-component rows, the entrywise product of their cross products determines the off-diagonal complement matrix; its difference from the two literal outer products is the negative sum of two exchanged outer products.

**Theorem 1.3 (Proper rotation products satisfy each row quintic).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.row_quintic_vanishing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.row_quintic_vanishing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual two proper rotation matrices satisfy their cofactor identities through Mathlib adjugate, then consume the rank-two factorization and exact determinant formula.

**Theorem 1.4 (All three row and three column quintics vanish on proper rotation products).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.six_quintics_vanishing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.six_quintics_vanishing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal theorem treats all cyclic rows and transposed rotation products. The quaternionic Walsh identification with squared real order-four orthogonal matrices and the exact coefficient-space basis identification with the published Chen–Dey ideal are written proofs separately; this native module establishes the full six-form rotation-product vanishing, not the general naive-equations sufficiency question.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.crossed_row_factorization`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.homogeneous_determinant`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.row_quintic_vanishing`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants.six_quintics_vanishing`
