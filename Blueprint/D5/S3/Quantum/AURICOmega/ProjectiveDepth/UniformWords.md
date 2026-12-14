# Uniform words on the two gate sides

## Abstract

Uniform words on the two gate sides.

**Theorem 1.1 (The side law counts actual words).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords.uniform_word_class_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords.uniform_word_class_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Words of depth d each have probability (1/8)^d. The side law sums the probabilities of words whose quaternion product lies in a given signed projective class.

**Theorem 1.2 (Counting two independently sampled side words).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords.uniform_bilateral_word_expectation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords.uniform_bilateral_word_expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The expectation of any real function of the two endpoint classes uses the product of the two side laws.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords.uniform_bilateral_word_expectation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords.uniform_word_class_law`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw](UniformSideLaw.md)
