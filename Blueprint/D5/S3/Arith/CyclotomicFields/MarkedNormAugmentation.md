# Norm-zero cyclic class augmentation

## Abstract

Norm-zero cyclic class augmentation

**Theorem 1.1 (The norm-zero prime-power action yields the sharp uniform augmentation upper bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.norm_zero_augmentation_iterate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.norm_zero_augmentation_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual endomorphism norm is expanded using the integral polynomial identity and exact prime-power binomial factorization. Weighted recurrence gives the zero iterate one degree below the full group-ring bound. Universal sharpness and attachment to ideal classes are written arguments.

**Theorem 1.2 (A fixed marked class hitting the actual genus quotient generates the whole module).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.marked_generation_of_norm_zero_action`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.marked_generation_of_norm_zero_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm-zero operator theorem supplies the nilpotent iterate to the existing frozen fixed_hits_quotient theorem on integer multiples. No independent nilpotent Nakayama duplication; the actual number-field class attachment remains written.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.marked_generation_of_norm_zero_action`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.norm_zero_augmentation_iterate`
- Dependency: [D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent](ReflectionIdealDescent.md)
