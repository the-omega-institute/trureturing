# Exact real complete positivity of the rational obstruction

## Abstract

RationalCPOrderElevenReal

This companion uses the same literal eleven-by-eleven rational target from RationalCPOrderEleven, rather than an abstract surrogate. It encodes the thirteen nonnegative weighted atoms by pairs of rationals interpreted at t equal to the positive square root of three divided by four. Exact coefficient multiplication and kernel decision check all Gram entries; real square roots absorb the nonnegative weights to give an ordinary nonnegative factor. The source is the order-eleven compression of Schubr's cycle-and-event field obstruction. Exact real cp-rank twelve and quadratic-field width thirteen remain written-level refinements, not claims of this native module.

**Theorem 1.1 (All 121 exact weighted Gram entries).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.pairGram_eq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.pairGram_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every entry of the thirteen-atom weighted Gram has rational coefficient equal to the literal target and zero coefficient of t. Pair multiplication uses t squared equal to three sixteenths.

**Theorem 1.2 (Exact real weighted factorization).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.weighted_gram`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.weighted_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation of rational pairs at t preserves multiplication and finite sums, connecting the exact coefficient certificate to the real weighted Gram of the actual target.

**Theorem 1.3 (Ordinary real factor is entrywise nonnegative).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every exact atom coordinate is nonnegative and each weight is nonnegative, so multiplying each atom by the square root of its weight preserves nonnegativity.

**Theorem 1.4 (Ordinary real Gram equals the literal target).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_gram`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The thirteen-column real matrix times its transpose equals the rational target mapped into the real numbers. This is an equality of mathlib matrices, not only a numerical fit.

**Theorem 1.5 (A rational completely positive matrix with no rational factor).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordinary nonnegative real factor exists, while the native arbitrary-width nonfactorization theorem excludes every finite nonnegative rational matrix factor of exactly the same order-eleven target. No claim of least possible order or a new global resolution of the already-disproved general rational complete-positivity conjecture is made.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.counterexample`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.pairGram_eq`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_gram`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.realFactor_nonneg`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderElevenReal.weighted_gram`
- Dependency: [D5/S3/LinearAlgebra/RationalCPOrderEleven](RationalCPOrderEleven.md)
