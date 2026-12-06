# A change in modular energy invisible to first-order purity

## Abstract

Full pinching admits normalized amplitude perturbations with zero purity response and positive modular response.

**Definition 1.1 (An eight-level reference).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.reference`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.reference` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The reference amplitude is (1,2,4,1,1,1,1,1), with squared norm 26. All eight diagonal populations are positive.

**Definition 1.2 (Full pinching).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.population`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.population` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a nonzero amplitude vector, full pinching retains the eight squared components divided by their sum. A common nonzero multiplier on the amplitudes leaves these populations invariant.

**Definition 1.3 (Linear entropy).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.deficit`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.deficit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One minus the sum of squared populations is one minus the trace of the square of the fully pinched density.

**Definition 1.4 (Expectation of a fixed modular operator).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.modularMean`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.modularMean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each level's energy is the negative natural logarithm of its reference probability. The expectation uses the populations of the perturbed preparation. The reference probabilities in the logarithms stay fixed.

**Definition 1.5 (Proportional first variations).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.claim`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At this reference, one real coefficient would need to convert the first variation of the purity deficit into the first variation of the modular expectation for every real amplitude velocity.

**Theorem 1.6 (An independent modular response).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Vary the first three amplitudes with velocities 2, −5/4 and 1/8; keep the other five fixed. The squared norm has zero derivative. The first three population derivatives are then 4/26, −5/26 and 1/26. Their total and their inner product with the reference population vanish. The resulting derivative of the purity deficit is zero, while the derivative of the fixed modular expectation is 3 log(4)/26, strictly positive. At rational parameter values these amplitudes represent integer rays after clearing denominators.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.deficit`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.modularMean`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.population`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.reference`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.result`
