# Laws on pairs of equal-product phase tuples

## Abstract

A shared phase rotation realizes prescribed real moments on pairs with equal phase products.

**Theorem 1.1 (Support under a continuous map).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.support_map_of_compact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.support_map_of_compact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a measure on a compact second-countable Borel space and a continuous map to a Hausdorff Borel space, the support of the pushforward is the image of the support. Compactness makes the image closed. Every neighborhood of an image point has a preimage of positive measure.

**Definition 1.2 (The shared rotation law).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive tuple lengths h and k, start with independent product-one tuples and one independent Haar circle phase u. Multiply the first tuple by u^k and the second by u^h. Each product-one law mixes normalized Haar probability with the uniform permutation law of a normalized root word, using permutation weight (d−1)/(2d) at tuple length d.

**Theorem 1.3 (Support on the equal-product set).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shared rotation gives the two tuples the same product. Every equal-product pair arises this way by taking an hk-th root of that product. The source probability has full support, so the support of the pushforward is exactly the equal-product set.

**Theorem 1.4 (Real pair moments on the first tuple).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_left_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_left_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive h and k, the first-tuple mean is zero for products and one for a same-index quotient. For a quotient of distinct coordinates it is −1/(2h).

**Theorem 1.5 (Real pair moments on the second tuple).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_right_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_right_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive h and k, the second-tuple mean is zero for products and one for a same-index quotient. For a quotient of distinct coordinates it is −1/(2k).

**Theorem 1.6 (Mixed real pair moments for unequal lengths).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_pair_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_pair_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive unequal h and k, the mean of the product of any two real pair readouts, one from each tuple, equals the product of their prescribed means. The common Haar rotation removes every nonzero character. The potential cancellation between two nonzero pair harmonics requires h = k.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_left_mean`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_pair_mul`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_real_right_mean`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.sharedPhaseLaw_support`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.support_map_of_compact`
- Dependency: [D5/S3/Fourier/WeightedIntegerRelations](../../../Fourier/WeightedIntegerRelations.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw](StretchedPhaseLaw.md)
