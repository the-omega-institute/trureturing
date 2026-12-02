# Registered return of a closed normal word

## Abstract

Register the ambient return of a closed equal-norm normal word using one based integer remainder.

**Theorem 1.1 (The two numerator products carry the initial normal to the same registration).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.normal_word_registration`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.normal_word_registration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In one leg, multiplying the left numerator by the starting normal agrees with multiplying the finishing normal by the right numerator. Both products are the common squared norm times the sum of the two normals.

Associativity transports this equality through the ordered prefix products.

**Theorem 1.2 (One remainder controls every registered ambient probe).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.registered_closed_normal_return`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.registered_closed_normal_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Closure identifies the final normal with the initial normal. The two numerator products therefore agree on the registration between the ambient and based probes.

Apply the based commutator identity for the right word, then carry that identity to the ambient probe by left multiplication by the initial normal.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.normal_word_registration`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.registered_closed_normal_return`
- Dependency: [D5/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement](ClosedNormalProbeDisplacement.md)
- Dependency: [D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility](TaggedBilateralDivisibility.md)
