# Divisibility of a tagged bilateral update

## Abstract

Radial tags give an exact guard for a normalized bilateral quaternion update.

**Theorem 1.1 (Every enabled rule passes its radial guard).**

Lean statement: `D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_requires_guard`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_requires_guard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For guard-coprime norm factors, output tag and input readout, an integral tagged quotient implies that the guard divides the input tag. The test applies to a competing rule without assuming that its original denominator divides the untagged numerator on this input.

**Theorem 1.2 (The guard tests the input tag).**

Lean statement: `D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The untagged input is paired with an integer quaternion readout witness. The bilateral numerator admits division by the original denominator on that input. The added guard is coprime to the product of the output tag, the two squared norms, and the absolute value of the readout. The tagged numerator admits division by the guard times the original denominator exactly when the guard divides the input tag.

Pair a possible integral quotient with the bilateral image of the readout witness. The two squared norms multiply the resulting scalar readout. Taking its absolute value and canceling the coprime factor proves necessity. For sufficiency, multiply the original integral quotient by the output tag and the quotient of the input tag by the guard.

In a prescribed finite Omega–FRACTRAN word, this criterion separates the radial instruction guard from the normalized quaternion action.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_requires_guard`
