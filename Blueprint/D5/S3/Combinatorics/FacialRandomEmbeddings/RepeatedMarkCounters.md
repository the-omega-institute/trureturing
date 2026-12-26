# Repeated physical mark observation: exact counters

## Abstract

Repeated physical mark observation: exact counters

**Theorem 1.1 (Exact repeated physical likelihood).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_repeated_nonempty_likelihood`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_repeated_nonempty_likelihood` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For one fixed nonempty cap mask and independent unconditioned physical draws, the checked actual literal raw-word law factors through a product all-through reference measure and one exact local counter at each site. The singleton factor uses the number of marks 2 or 3 or a six sentinel; in the multiple-cap case a cap contributes precisely when every observed mark there is 1.

**Theorem 1.2 (Exact common reference-fibre reconstruction identity).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_nonempty_counter_reconstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_nonempty_counter_reconstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every observation fibre, the literal law and the common through reference satisfy the cross-multiplied conditional reconstruction identity. This is the finite likelihood sufficiency mechanism for the actual nonempty fixed-mask experiment, not a statement about fixed-excess conditioning or arbitrary population-law estimation. The special empty-mask supplement and Gaussian sampling threshold are separate written mathematics.

**Theorem 1.3 (Exact normalized common reconstruction kernel).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_nonempty_counter_conditional_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_nonempty_counter_conditional_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common reference fibre has strictly positive mass, and its normalized conditional weights reconstruct the literal repeated physical likelihood for every nonempty mask from the counter distribution. The record is therefore sufficient for every finite decision problem in this experiment.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_nonempty_counter_conditional_lift`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_nonempty_counter_reconstruction`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters.actual_repeated_nonempty_likelihood`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondMarkTomography](DiamondMarkTomography.md)
