# Physical mark count transport

## Abstract

Physical mark count transport

**Theorem 1.1 (Exact double-mark count shift in the fixed-excess inventory).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replacing two excess-one marks by one excess-two and one zero mark gives an exact rational transport identity. Summing over the literal inventory count classes yields the expectation of the excess-two count as 7/2 times the indicated one-mark falling-product moment divided by the shifted zero count.

**Theorem 1.2 (Exact quintuple-mark count shift in the fixed-excess inventory).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replacing five excess-one marks by one excess-five and four zero marks transports the physical count weight by the exact factor (7/4)^4. The finite expectation identity includes zero contributions at the histogram boundary.

**Theorem 1.3 (Exact physical missing-site coefficient correction).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a through carrier of size s+1 and fixed excess at most s, the exact distinguished-site zero-mark ratio 14 Z_s/Z_(s+1) is resolved by the two physical transport moments. Normalization and changing the carrier size use the protected inventory expansion and multinomial coefficient step. The growing-carrier asymptotic window and numerical remainder bounds remain separate written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank](MarkObservationRank.md)
