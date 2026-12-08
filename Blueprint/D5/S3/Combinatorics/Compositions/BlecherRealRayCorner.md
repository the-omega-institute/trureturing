# Real northwest-ray visibility

## Abstract

Real northwest rays and their lattice-corner test in composition bargraphs.

**Definition 1.1 (A clear northwest ray).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.NwRayVisible`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.NwRayVisible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The ray toward the light from (x,y) visits (x − t,y + t) for all real t > 0. Each occupied open unit square obstructs it. Boundary contact permits grazing when the ray misses every occupied open square.

**Theorem 1.2 (Column clearance).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.nwRayVisible_iff_column_clearance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.nwRayVisible_iff_column_clearance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For y ≥ 0, each column i with i < x must have its top at or below the height of the ray at the right boundary, or at or below y. If both fail, the floor of the entry height identifies an occupied row. Moving a positive distance smaller than the room in that row and column supplies a point strictly inside the obstructing square.

**Theorem 1.3 (The lattice-corner criterion).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.nwRayVisible_iff_cornerLit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.nwRayVisible_iff_cornerLit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

At an integral x within the bargraph span, each reached column lies wholly to the west. For each i < x the conserved intercept x + y must be at least i + 1 + height(i). Equality permits grazing. The maximum of the predecessor heights in skew coordinates gives CornerLit. The correspondence includes both ends of the span.

**Theorem 1.4 (The predecessor inequalities).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.cornerLit_iff_predecessor_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.cornerLit_iff_predecessor_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The arithmetic corner test requires the cutoff for every preceding column. At x = 0 the predecessor list is empty.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.NwRayVisible`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.cornerLit_iff_predecessor_cutoff`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.nwRayVisible_iff_column_clearance`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRayCorner.nwRayVisible_iff_cornerLit`
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIllumination](BlecherIllumination.md)
