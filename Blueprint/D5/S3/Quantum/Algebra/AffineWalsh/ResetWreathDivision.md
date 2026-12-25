# Dividing the regular reset wreath action

## Abstract

The conjugation lift embeds in the regular reset wreath and maps onto the affine endomorphisms.

**Theorem 1.1 (Idempotence in the regular reset wreath).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.regularResetWreath_idempotent_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.regularResetWreath_idempotent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The group multiplier is the second output at the input consisting of zero and the group identity. Idempotence forces this multiplier to be the identity by group cancellation. With the group coordinate fixed, iteration uses the same reset twice, which agrees with applying it once.

**Theorem 1.2 (The concrete conjugation lift gives the scalar-affine quotient).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.liftMonoid_divides_regularResetWreath`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.liftMonoid_divides_regularResetWreath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reset monoid consists of the identity and the constant maps. Every reset is idempotent. In the product of two lifted pairs, the first unit conjugates the second reset before the resets compose. The unit coordinates multiply.

An affine map with a nonzero multiplier lifts through the affine-unit register. A constant map lifts as a reset. The surjective homomorphism sends each lifted pair to the composite of its reset after its affine unit.

Change the field coordinate by the inverse of the current group coordinate. The lifted reset at each destination group coordinate then lies in the reset monoid, giving an injective homomorphism into the regular wreath action.

**Theorem 1.3 (The scalar affine monoid divides the regular reset wreath).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.scalarAffine_divides_regularResetWreath`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.scalarAffine_divides_regularResetWreath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The concrete conjugation lift supplies the submonoid together with both maps.

**Theorem 1.4 (The reset maps are the constants and the identity).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.resets_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.resets_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each field element gives a distinct constant map. The identity differs from every constant because its values at zero and one are distinct.

**Theorem 1.5 (The conjugation lift has one element per reset and unit pair).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.liftMonoid_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.liftMonoid_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second output of a lifted map at the identity register determines the scalar affine unit. After this unit is fixed, its inverse recovers which reset was applied to the field coordinate.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.liftMonoid_card`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.liftMonoid_divides_regularResetWreath`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.regularResetWreath_idempotent_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.resets_card`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision.scalarAffine_divides_regularResetWreath`
