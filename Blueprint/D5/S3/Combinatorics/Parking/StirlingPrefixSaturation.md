# Exact occupied-prefix saturation for Stirling parking

## Abstract

StirlingPrefixSaturation

A prefix of n+1 positive bounded preferences with displacement at most one fills exactly the interval 1 through n+1. The remaining spots and preferences are forced by the literal parking readout.

**Theorem 1.1 (Literal occupied-prefix saturation).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal occupied-prefix saturation for the actual firstFree parking process.

**Theorem 1.2 (Forced chronological parking after saturation).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.parkAux_filled`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.parkAux_filled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Forced chronological parking after saturation for the actual firstFree parking process.

**Theorem 1.3 (Exact actual suffix landing vector).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact actual suffix landing vector for the actual firstFree parking process.

**Theorem 1.4 (Unique suffix reconstruction by literal displacement).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unique suffix reconstruction by literal displacement for the actual firstFree parking process.

**Theorem 1.5 (Exact displacement prefix extraction).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.dis_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.dis_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact displacement prefix extraction for the actual literal parking readout.

**Theorem 1.6 (Equal saturated displacement forces equal preference suffix).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_equal_suffix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_equal_suffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal saturated displacement forces equal preference suffix for the actual literal parking readout.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.dis_prefix`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.parkAux_filled`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_equal_suffix`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_prefix`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingPrefixSaturation.saturated_suffix_inverse`
- Dependency: [D5/S3/Combinatorics/Parking/StirlingOrbitSeed](StirlingOrbitSeed.md)
