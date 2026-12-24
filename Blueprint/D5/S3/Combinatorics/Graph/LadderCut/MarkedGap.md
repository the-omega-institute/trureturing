# Transfer of marks in a ladder run

## Abstract

Capped gaps characterize when ordered marked columns can be placed and transferred between homogeneous intervals.

**Definition 1.1 (Realization of a capped gap profile).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.Realizes`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.Realizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An interval of length N with a marked columns has a + 1 unmarked gaps, including the two end gaps when there are marks and the single whole-interval gap when there are none. Their lengths sum to N − a and clip entry by entry to the given profile at cap B.

**Theorem 1.2 (Exact interval-length criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a profile of a + 1 entries each at most B, realization at length N holds exactly when the sum of the entries plus a is at most N, with equality required if no entry reaches B. An entry equal to B can absorb all surplus columns.

**Theorem 1.3 (Transfer between large intervals).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Realization is equivalent at any two lengths at least a + B(a + 1). At those lengths a realizable profile must contain a saturated gap. For cap three and at most three marks, length 15 on either side of the splitter suffices.

**Theorem 1.4 (Recover and construct marked offsets).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_iff_ordered_offsets`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_iff_ordered_offsets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A realization yields a strictly increasing list of exactly a offsets in the half-open interval from zero to N. Each gap except the last ends at the next marked offset. Reading the gap lengths back from the offsets and clipping them recovers the input profile. Conversely, any such offsets give a realization. Zero-length gaps permit consecutive marks and marks in the first or last column. With no marks the gaps consist of the whole interval. Composing this equivalence with the transfer result constructs marks in the target interval. Preservation of the ladder support and exchange predicates is a separate graph statement.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.Realizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_iff_ordered_offsets`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.realizes_transfer`
