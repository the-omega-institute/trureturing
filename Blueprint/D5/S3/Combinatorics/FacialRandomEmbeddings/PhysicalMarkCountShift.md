# Physical mark count transport

## Abstract

Physical mark count transport

**Theorem 1.1 (Existing physical histogram count in factorial form).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.countMass_factorial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.countMass_factorial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing exact physical count-mass factorial lemma is exposed without changing its statement or proof, so the reversed high-excess inventory can consume the same physical weights.

**Theorem 1.2 (Existing physical two-one-mark count transport).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.double_count_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.double_count_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing count transport proof is unchanged. Its reverse-deficit interpretation supplies the mixed deficit-three and deficit-five moment of the high-excess histogram.

**Theorem 1.3 (Exact double-mark count shift in the fixed-excess inventory).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replacing two excess-one marks by one excess-two and one zero mark gives an exact rational transport identity. Summing over the literal inventory count classes yields the expectation of the excess-two count as 7/2 times the indicated one-mark falling-product moment divided by the shifted zero count.

**Theorem 1.4 (Exact quintuple-mark count shift in the fixed-excess inventory).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replacing five excess-one marks by one excess-five and four zero marks transports the physical count weight by the exact factor (7/4)^4. The finite expectation identity includes zero contributions at the histogram boundary.

**Theorem 1.5 (Exact physical missing-site coefficient correction).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a through carrier of size s+1 and fixed excess at most s, the exact distinguished-site zero-mark ratio 14 Z_s/Z_(s+1) is resolved by the two physical transport moments. Normalization and changing the carrier size use the protected inventory expansion and multinomial coefficient step. The growing-carrier asymptotic window and numerical remainder bounds remain separate written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.countMass_factorial`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.double_count_shift`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank](MarkObservationRank.md)
