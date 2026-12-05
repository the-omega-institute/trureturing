# Difference weights under additive maps

## Abstract

An injective image pushes ordered difference weights forward by summing over difference fibers.

**Definition 1.1 (Support of the ordered differences).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceSupport`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set T in an additive group, the support consists of the shifts y − x attained by some ordered pair (x, y) in T × T.

**Theorem 1.2 (Weight of an image shift).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_image_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_image_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an additive homomorphism L injective on T, the weight of the image set L(T) at a is the sum of the template weights over all differences d of T with L(d) = a. Injectivity on T makes each ordered pair of image points lift uniquely.

**Theorem 1.3 (Weight outside the image of the support).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_image_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_image_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same injectivity condition, any shift outside the image of the difference support has weight zero.

**Theorem 1.4 (Injectivity from the differences mapped to zero).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.injOn_iff_no_nonzero_difference_sent_to_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.injOn_iff_no_nonzero_difference_sent_to_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An additive homomorphism is injective on T exactly when every difference d of T with L(d) = 0 satisfies d = 0. A collision of images of distinct points would produce a nonzero difference mapped to zero.

**Theorem 1.5 (Zero belongs to the support of a nonempty set).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.zero_mem_differenceSupport`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.zero_mem_differenceSupport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When T is nonempty, any point of T paired with itself supplies the zero difference.

**Theorem 1.6 (Translation preserves the weight of each shift).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_translate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In an additive commutative group, translating T by b keeps its weight at every shift a. Translating both entries of an ordered pair preserves their difference.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceSupport`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_image_eq_sum`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_image_eq_zero`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.differenceWeight_translate`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.injOn_iff_no_nonzero_difference_sent_to_zero`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.zero_mem_differenceSupport`
- Dependency: [D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights](DifferenceWeights.md)
