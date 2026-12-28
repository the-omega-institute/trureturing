# Conjugation telescope and the exact alternating group-abelianization defect

## Abstract

GlobalOrderDefect

**Theorem 1.1 (Two successive conjugation differences telescope to the combined conjugation).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.conjugation_telescope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.conjugation_telescope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitute the ordered relation between the defect and the normalized conjugacy potential. The intermediate potential cancels, by literal group multiplication. No commutative or nilpotency-class hypothesis is used.

**Theorem 1.2 (Expansion of the global conjugation telescope gives the exact translation identity).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_translate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding the additive defect cancels the common u-values and expresses translation by an arbitrary group element. This is the structural step globalizing the class-two cocycle argument.

**Theorem 1.3 (The ordered observation defect is additive under multiplication in the first argument).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_left_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_left_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the translation identity first at the group identity and then for arbitrary inputs. Additive normalization of the defect at identity gives the desired group homomorphism law.

**Theorem 1.4 (The ordered observation defect is additive under multiplication in the second argument).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_right_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_right_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reversed product potential shows the defect is skew. First-variable additivity therefore implies second-variable additivity for every group with an additive abelian target.

**Theorem 1.5 (The defect factors through a genuine biadditive pairing on the actual group abelianization).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.abelianPairing_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.abelianPairing_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First lift the additive-in-first-variable group homomorphism through Mathlib's actual abelianization universal property. Second-variable additivity lifts the resulting additive-homomorphism-valued map through the same abelianization. The evaluation theorem recovers the original defect exactly.

**Theorem 1.6 (The canonical four-slot observation quotient defect has this abelianization pairing).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Specialize to the canonical U and K functions into the actual imported paired-boundary quotient. Evaluation is the literal normalized conjugacy-potential difference at the forward and reversed products.

**Theorem 1.7 (The pairing into the actual observation quotient is alternating).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_alternating`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_alternating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every abelianization class has a representative. The self-product has zero ordered defect because its two orders agree, so the descended pairing is alternating.

**Theorem 1.8 (Actual commuting pairs are annihilated by the native alternating observation pairing).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_commuting`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_commuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commuting elements have the identical forward and reverse product. The native ordered potential identity therefore kills their wedge pairing. The subsequent full commuting-wedge quotient and explicit finite group invariant formulas are separate written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.abelianPairing_eval`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_alternating`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_commuting`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.actualAbelianPairing_eval`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.conjugation_telescope`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_left_mul`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_right_mul`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalOrderDefect.defect_translate`
- Dependency: [D5/S3/Combinatorics/Probability/BothOrderGroupMarginal](BothOrderGroupMarginal.md)
