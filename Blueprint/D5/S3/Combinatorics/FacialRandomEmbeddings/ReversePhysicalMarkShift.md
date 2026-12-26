# Actual reverse-deficit count transport

## Abstract

Actual reverse-deficit count transport

**Theorem 1.1 (Exact full physical histogram membership).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.mem_reverseHist`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.mem_reverseHist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The feasible excess-five and excess-two counts satisfy both the literal fixed-excess bound and the available-site bound. This original helper is exposed only for direct reuse in the finite conditional probe rigidity theorem.

**Theorem 1.2 (Exact physical count and excess balance).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.reverse_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.reverse_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every feasible count profile obeys the literal total site and fixed-excess identities. This original helper is exposed only for direct reuse in the finite conditional probe rigidity theorem.

**Theorem 1.3 (The full high-excess physical histogram is normalized).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_hist_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_hist_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected literal inventory expansion is reindexed with both physical feasibility conditions retained, so the moment denominator remains the actual fixed-excess carrier coefficient even beyond the low-excess range.

**Theorem 1.4 (Exact missing-mark third falling moment).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_missing_third_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_missing_third_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five deficit-three marks exchange for three deficit-five marks and two deficit-zero marks. The exact physical count ratio is 343/2048, and the finite bijection retains the physical high-excess support.

**Theorem 1.5 (Exact deficit-four third falling moment).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_four_third_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_four_third_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Four deficit-three marks exchange for three deficit-four marks and one deficit-zero. The corresponding exact finite expectation multiplier is 1/16.

**Theorem 1.6 (Exact mixed missing and deficit-three moment).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_mixed_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_mixed_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Using the same physical count exchange already proved in the original excess coordinates, two deficit-four marks exchange for one deficit-three and one missing mark, giving the exact factor 7/2. No high-excess restriction is needed for this identity.

**Theorem 1.7 (Explicit finite high-excess missing third-moment estimate).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_missing_third_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_missing_third_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual excess balance bounds the deficit-three count and leaves at least half the carrier at reverse deficit zero. Combined with the exact physical normalization and the missing-mark transport, this gives the explicit bound proportional to the fifth power of the deficit divided by the squared carrier size. The coupon-window asymptotics and lattice residue phase diagram remain separately proved written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_four_third_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_hist_normalized`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_missing_third_bound`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_missing_third_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.actual_reverse_mixed_moment`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.mem_reverseHist`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift.reverse_balance`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift](PhysicalMarkCountShift.md)
