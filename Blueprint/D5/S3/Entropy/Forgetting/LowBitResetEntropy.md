# Shannon entropy of a low-bit reset

## Abstract

A deterministic reset joins each pair of words that differ in the low bit.

**Definition 1.1 (Clear the low bit of a finite word).**

Lean statement: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.lowBitReset`

*Formalization.* `D5/S3/Entropy/Forgetting/LowBitResetEntropy.lowBitReset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write the input as twice its quotient by two plus its low bit. The reset keeps that quotient and sets the low bit to zero.

**Theorem 1.2 (Each reachable word has two preimages).**

Lean statement: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.reset_carrier_and_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/Forgetting/LowBitResetEntropy.reset_carrier_and_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each pair contributes its even word to the image. Distinct pairs give distinct outputs, and the two values of the low bit give the two preimages of each such output.

**Theorem 1.3 (A uniform input loses one Shannon bit).**

Lean statement: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.uniform_reset_shannon_bit`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/Forgetting/LowBitResetEntropy.uniform_reset_shannon_bit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty word carrier the reset adds the two equal masses in every pair. The output is uniform on the even words, with zero mass on odd words. The two uniform entropies differ by the natural logarithm of two, which is one Shannon bit.

**Theorem 1.4 (Exact prior condition for preservation of entropy).**

Lean statement: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.reset_preserves_entropy_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/Forgetting/LowBitResetEntropy.reset_preserves_entropy_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a probability law, deterministic forgetting preserves Shannon entropy exactly when the input support stays injective. Here the only possible collision is between the two words of one pair. Thus at most one of these two words can have positive mass. A law already supported on even words satisfies this condition.

## References

- Truth anchor: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.lowBitReset`
- Truth anchor: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.reset_carrier_and_fibers`
- Truth anchor: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.reset_preserves_entropy_iff`
- Truth anchor: `D5/S3/Entropy/Forgetting/LowBitResetEntropy.uniform_reset_shannon_bit`
- Dependency: [D5/S3/Entropy/Forgetting/DeterministicEntropyEquality](DeterministicEntropyEquality.md)
