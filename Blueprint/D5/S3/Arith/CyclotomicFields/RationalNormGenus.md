# Rational norm genus characters and Cayley coefficients

## Abstract

Rational norm genus characters and Cayley coefficients

**Theorem 1.1 (The common relation is entirely in the plus coordinate).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.diagonal_relation_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RationalNormGenus.diagonal_relation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common change of the two local coordinates leaves the difference unchanged and changes only the sum by a multiple of the single generator. The converse uses an explicit half. The class-field identification of the coordinates is a separate arithmetic argument.

**Theorem 1.2 (A literal invariant character blocks a Cayley coefficient).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.full_coefficient_divisible`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RationalNormGenus.full_coefficient_divisible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rotation-invariant character annihilates the original Cayley image by cancellation of its surjective denominator. When the actual even generator has normalized value one, its quadratic multiplication coefficient is divisible by the full character order.

**Theorem 1.3 (The scalar coinvariant reduction has its exact principal kernel).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.rank_two_coinvariant_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RationalNormGenus.rank_two_coinvariant_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reduction to the greatest-common-divisor modulus is onto, with kernel exactly the principal multiples of the actual Cayley coefficient. The proof uses integral Bezout and works without a chosen nonzero coefficient.

**Theorem 1.4 (Vanishing coinvariants force the cubic primary group to vanish).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.cubic_coinvariant_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RationalNormGenus.cubic_coinvariant_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The third difference of a cubic rotation is exactly three times another integral endomorphism. Iterating it through the actual exponent bound shows that a surjective difference can act only on the zero group.

**Theorem 1.5 (The two tame cubics have the same literal anchor factors).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.same_anchor_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RationalNormGenus.same_anchor_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the same rational prime three, both cubic residue polynomials factor as the same degree-one factor times the same irreducible quadratic. The written number-field comparison uses their different uniformizer norm classes; this polynomial endpoint does not assert that ideal-class calculation by itself.

**Theorem 1.6 (Exact tame local norm readouts distinguish the fields).**

Lean statement: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.tame_local_norm_values`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/RationalNormGenus.tame_local_norm_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal prime-three residue is a noncube in both residue fields. At the second tame prime, the residue of thirty-one has the same nontrivial cubic character, providing the uniformizer comparison once the exact field norm is used. No hypothetical Wall–Sun–Sun prime is evaluated.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.cubic_coinvariant_zero`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.diagonal_relation_iff`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.full_coefficient_divisible`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.rank_two_coinvariant_kernel`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.same_anchor_reduction`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/RationalNormGenus.tame_local_norm_values`
