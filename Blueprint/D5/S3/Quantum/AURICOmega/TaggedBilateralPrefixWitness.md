# Transporting the radial readout

## Abstract

Integer readouts persist through denominator-cleared bilateral prefixes.

**Theorem 1.1 (A normalized step scales the transported dot product).**

Lean statement: `D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.dot_after_bilateral_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.dot_after_bilateral_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the same integer bilateral numerator to the original readout witness. If the product of the two squared norms is the square of the ordinary denominator, the new state's dot product with this witness equals the old dot product multiplied by the denominator.

The two-sided dot-product identity gives one factor of the denominator squared. The integral update equation contributes one denominator on the output side. Cancellation leaves the other factor.

**Theorem 1.2 (A guard-coprime readout persists through every integral prefix).**

Lean statement: `D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.transported_guard_coprime_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.transported_guard_coprime_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witness sequence starts at the supplied integer witness and is updated by the bilateral numerator. If each ordinary denominator is coprime to the guard, every prefix through the given length keeps the absolute dot product coprime to the guard.

The preceding step identity transfers the absolute dot product by multiplication with the denominator. Euclidean divisibility shows that a product of two guard-coprime factors is guard-coprime, so induction gives the result with the same guard used in the exact instruction test.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.dot_after_bilateral_step`
- Truth anchor: `D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.transported_guard_coprime_prefix`
- Dependency: [D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility](TaggedBilateralDivisibility.md)
