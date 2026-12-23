# Exact four-state cap transfer

## Abstract

Exact four-state cap transfer

**Theorem 1.1 (All positive weighted closed trace powers survive cap compression).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_weighted_cap_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_weighted_cap_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The receiving cap retains its original left length and entire destination weight. Only the previous cap's outgoing length is needed. This quotient composes with the cap branch of the literal diamond sampler without treating physical gluing or a complete joint law as already formalized.

**Theorem 1.2 (The twelve-cutoff cap transfer has a literal four-by-four integer matrix).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_threshold_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_threshold_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact matrix comes from the actual 64 normalized directed local codes. Through columns are zero here. The global identification of the physical event with this cap branch is not asserted by this Lean declaration.

**Theorem 1.3 (The complete cap-threshold trace sequence obeys a four-term recurrence).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.four_lag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.four_lag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recurrence follows by multiplying the exact matrix polynomial identity by arbitrary powers and taking traces. It is not extrapolated from finite samples.

**Theorem 1.4 (Four initial tail equations exclude every rational three-lag relation).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.no_three_lag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.no_three_lag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact linear combination of four equations contradicts a nonzero integer certificate. The conclusion is limited to homogeneous linear recurrences; it does not exclude nonlinear or time-varying compression.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.four_lag`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_threshold_trace`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.literal_weighted_cap_trace`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace.no_three_lag`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer](LiteralDiamondConnectorTransfer.md)
