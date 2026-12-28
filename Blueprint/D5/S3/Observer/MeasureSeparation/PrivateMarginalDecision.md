# Dominant convolution and exact affine inversion

## Abstract

Strict affine-risk obstruction on the four-bit marginal decision cube

**Theorem 1.1 (Nearest-neighbor convolution preserves affine Boolean functions).**

Lean statement: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the literal four-bit cube the constant and four coordinate coefficients transform explicitly. The constant mixes with the four neighbor weights; each coordinate coefficient is multiplied by one plus the total weight minus twice its own weight.

**Theorem 1.2 (Strict diagonal dominance makes the finite convolution injective).**

Lean statement: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For four nonnegative neighbor weights whose sum is smaller than one, maximize the absolute difference of two fields on the finite cube. Equal convolutions imply that this maximum is at most itself times the weight sum. The fields must coincide.

**Theorem 1.3 (An affine convolution forces the original field to be affine).**

Lean statement: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.affine_of_convolution_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.affine_of_convolution_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same strict dominance hypotheses, every affine coefficient has an explicit inverse with positive denominator. By the injectivity theorem, any field whose convolution is affine equals this affine preimage.

**Theorem 1.4 (No normalized majority law can satisfy the singleton-minority affine Bayes face).**

Lean statement: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.singleton_affine_risk_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.singleton_affine_risk_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual finite probability Law of AdditiveMarginalFidelity. If its mass vanishes at zero and at each of the four singleton words, and convolving its mass minus one seventh of the point mass at zero gives an affine field with a strictly dominant kernel, the affine preimage is forced by those five values. Its mass correction sums to seventeen sevenths, contradicting normalization. This is the exact algebraic core of the private versus shared four-bit risk obstruction; the reduction from arbitrary private strategies to these hypotheses and the full quantitative separation are written proofs, not claims of this Lean endpoint.

**Theorem 1.5 (The corner-to-mass obstruction has a positive uniform tolerance).**

Lean statement: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.approximate_affine_mass_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.approximate_affine_mass_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No such normalized law minus the point-mass correction can lie within one hundredth uniformly of any affine field. The sum of an affine field is determined exactly by its five corner values; the forced zero values would give too much mass even allowing that tolerance.

**Theorem 1.6 (The two-adjacent minority affine coefficient pattern has an exact gap).**

Lean statement: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.two_adjacent_affine_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.two_adjacent_affine_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The written two-adjacent minority Bayes-face reduction yields one zero and three one-eighth singleton error coefficients. Their average at the specified marginal rates is short of the shared-optimal value twenty-three over four hundred forty-eight by exactly one over two hundred twenty-four.

## References

- Truth anchor: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.affine_of_convolution_affine`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.approximate_affine_mass_impossible`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_affine`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.convolution_injective`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.singleton_affine_risk_impossible`
- Truth anchor: `D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision.two_adjacent_affine_gap`
- Dependency: [D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity](AdditiveMarginalFidelity.md)
