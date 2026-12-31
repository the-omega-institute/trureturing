# Exact weighted-hyperplane recovery permutations

## Abstract

WeightedHyperplaneRecovery

The all-output arbitrary-unitary resource construction answering Roy and Gupta, arXiv:2609.28241v2, Section 6, uses an explicit weighted hyperplane over a finite field. This module proves the encoder and every authorized decoder are basis permutations, including their exact action on the actual encoded symbol. The quantum Schmidt-space instantiation, Choi-state reduction, and field characteristic case division are proved in the separate written resource-classification theorem.

**Definition 1.1 (Exact weighted-hyperplane encoder equivalence).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.encoder`

*Formalization.* `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.encoder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If the sum of weights is nonzero, adding the input scalar to every hyperplane coordinate gives an equivalence to the full signal-coordinate space. Its inverse divides the weighted sum by the total weight.

**Definition 1.2 (Every nonzero-weight deletion is a bijection).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.deleteCoordinate`

*Formalization.* `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.deleteCoordinate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The deleted coordinate is uniquely restored from the other coordinates by the defining weighted equation. This proves uniformity of the remaining signal symbols for a uniform hyperplane label.

**Definition 1.3 (Exact authorized decoder equivalence).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.authorizedDecoder`

*Formalization.* `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.authorizedDecoder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A selected encoded output symbol and the common hyperplane label determine the input symbol and the complementary output labels by an explicit inverse, so the authorized operation is a basis permutation.

**Theorem 1.4 (The authorized decoder recovers the original encoded input).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.decoder_on_encoder`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.decoder_on_encoder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying an authorized decoder to the actual selected symbol of the actual encoder gives exactly the original input scalar and all complementary encoder symbols, without abstract surrogates or separate compatibility premises.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.authorizedDecoder`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.decoder_on_encoder`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.deleteCoordinate`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.encoder`
