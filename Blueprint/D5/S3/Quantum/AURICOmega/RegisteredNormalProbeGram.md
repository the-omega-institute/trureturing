# Mixed Gram of a registered normal return

## Abstract

One closed-word remainder determines the mixed Gram and signed registered probe readings.

**Theorem 1.1 (Imaginary coordinates determine the commutator Gram).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.commutator_imaginary_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.commutator_imaginary_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real components commute. The imaginary part of a commutator is twice the cross product of the two imaginary vectors.

The dot product of the two commutators is four times the corresponding difference of products of imaginary dot products.

**Theorem 1.2 (One guard-square remainder determines every mixed displacement inner product).**

Lean statement: `D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.registered_normal_probe_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.registered_normal_probe_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same registered remainder supplies the commutator for each input probe.

Left and right multiplication scale every mixed inner product by the corresponding squared norms. The guard contributes its fourth power, and the imaginary-coordinate identity evaluates the remaining product.

A cyclic coordinate analyzer carries the same left and right norm factors. Only the displaced probe carries the squared guard. Each of these three signed readings measures one imaginary coordinate of the common remainder.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.commutator_imaginary_gram`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.registered_normal_probe_gram`
- Dependency: [D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn](RegisteredClosedNormalReturn.md)
