# Convex polygon return-layer crossing valence obstruction

## Abstract

CFMPPolygonReturnValence

The finite strict-crossing ledger with actual selected and transverse occurrence transport proves a degree deficit under explicit birth/death and return conditions. The written geometric theory derives these conditions for genuine closed planar layer loops. The exact octagon instance has eleven degree-four temporary owners. No minimum-five existence claim or unrestricted CFMP conclusion is made.

**Definition 1.1 (Strict cyclic diagonal crossing).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crosses`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crosses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two increasing endpoint pairs cross only when four distinct labels alternate, with common endpoints excluded.

**Definition 1.2 (Literal crossing indicator).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.hit`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.hit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural indicator of strict diagonal crossing.

**Definition 1.3 (Ordered quadrilateral positions).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.Quad`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.Quad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four strictly increasing cyclic positions specify the quadrilateral of a polygon flip.

**Definition 1.4 (Selected diagonal slots).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.diagonal`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.diagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two alternating opposite pairs of an ordered quadrilateral.

**Definition 1.5 (Transverse side slots).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.side`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.side` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four non-diagonal pairs that bound the same quadrilateral.

**Definition 1.6 (Selected crossing count).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.diagonalHits`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.diagonalHits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the strict crossings of the two actual selected diagonal slots.

**Definition 1.7 (Transverse crossing count).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.sideHits`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.sideHits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the strict crossings of the four actual side slots.

**Definition 1.8 (Reference diagonal event).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.returnHit`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.returnHit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indicator that the reference chord is one of the two flipped diagonals.

**Theorem 1.9 (Strict quadrilateral crossing budget).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.local_crossing_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.local_crossing_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The transverse crossing count plus twice the reference event is bounded by twice the selected crossing count.

**Definition 1.10 (Finite diagonal lifetime ledger).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.Ledger`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.Ledger` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each selected and transverse occurrence has its own lifetime owner, with the required endpoint-label transport.

**Definition 1.11 (Selected owner degree).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.selectedDegree`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.selectedDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of selected occurrences assigned to the same actual lifetime index.

**Definition 1.12 (Transverse owner degree).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.transverseDegree`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.transverseDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of transverse side occurrences assigned to the same lifetime index.

**Definition 1.13 (Total literal owner degree).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.degree`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.degree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Selected plus transverse occurrence counts for a lifetime.

**Definition 1.14 (Strict-crossing owner weight).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossingWeight`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossingWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indicator that the endpoint pair of a particular lifetime crosses the reference chord.

**Definition 1.15 (Crossing lifetime count).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossingCount`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossingCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count lifetime indices, including separate lifetimes with the same geometric pair.

**Theorem 1.16 (Selected incidence transport equality).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.selected_crossing_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.selected_crossing_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The owner-weighted selected degree sum is exactly the sum of local selected strict-crossing counts.

**Theorem 1.17 (Side incidence transport equality).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.side_crossing_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.side_crossing_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The owner-weighted transverse degree sum is exactly the sum of local strict side-crossing counts.

**Theorem 1.18 (Global crossing-degree deficit).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossing_degree_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossing_degree_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If each crossed owner has two selected incidences and there are at least two reference-diagonal events, the weighted degree sum is at least four below six times the crossing count.

**Theorem 1.19 (Some crossed lifetime has degree at most five).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.exists_crossing_degree_le_five`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.exists_crossing_degree_le_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the explicit closed-return lifetime hypotheses, a strictly crossing owner has degree at most five. The general geometric realization and reduction of loop histories to this ledger remain in the written theory.

**Definition 1.20 (Exact octagon return lifetime ledger).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagonLedger`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagonLedger` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sixteen-flip, twenty-nine-owner incidence table with literal selected and transverse slot transports.

**Theorem 1.21 (All eleven octagon temporary lifetimes have degree four).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_temporary_degree_four`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_temporary_degree_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Temporary owner indices thirteen through twenty-three each have precisely two selected and two transverse incidences.

**Theorem 1.22 (Exact octagon reference crossing count).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_reference_crossing_count`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_reference_crossing_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reference chord one to seven has four crossing lifetimes, total degree sixteen and two return events.

**Theorem 1.23 (General obstruction on the octagon ledger).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_crossing_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_crossing_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact octagon ledger satisfies the general lifetime hypotheses and has a strict crossing owner of degree at most five.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.Ledger`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.Quad`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crosses`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossingCount`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossingWeight`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.crossing_degree_deficit`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.degree`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.diagonal`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.diagonalHits`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.exists_crossing_degree_le_five`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.hit`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.local_crossing_budget`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagonLedger`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_crossing_obstruction`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_reference_crossing_count`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.octagon_temporary_degree_four`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.returnHit`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.selectedDegree`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.selected_crossing_sum`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.side`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.sideHits`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.side_crossing_sum`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence.transverseDegree`
