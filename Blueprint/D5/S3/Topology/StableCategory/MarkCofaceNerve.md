# Categorical covers from a nerve of marked faces

## Abstract

Categorical covers from a nerve of marked faces

**Theorem 1.1 (A nerve face has a common ambient facet).**

Lean statement: `D5/S3/Topology/StableCategory/MarkCofaceNerve.mem_cofacetNerve_iff_common_cofacet`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/MarkCofaceNerve.mem_cofacetNerve_iff_common_cofacet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Taking the union of the marked faces gives a common upper face. Finiteness lets that face extend to a maximal one, and downward closure gives the reverse implication.

**Theorem 1.2 (A fence to discrete nerve representatives gives a two-cover).**

Lean statement: `D5/S3/Topology/StableCategory/MarkCofaceNerve.hasCategoricalCover_double_subdivision_of_nerve`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/MarkCofaceNerve.hasCategoricalCover_double_subdivision_of_nerve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Send an ambient face containing a mark to the family of all marks it contains. Their union is below the original face. The nerve fence transports through these maps, and the representative unions can move independently through the ambient space. With the categorical avoiding region this gives a lower two-cover after two ordinary subdivisions.

**Theorem 1.3 (The ambient union map detects categoricity).**

Lean statement: `D5/S3/Topology/StableCategory/MarkCofaceNerve.categorical_aboveMarks_iff_unionMarks_nullhomotopic`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/MarkCofaceNerve.categorical_aboveMarks_iff_unionMarks_nullhomotopic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The union of a nerve face lies in the marked region. Conversely, the union of all marks below an ambient face is contained in that face. These two comparisons transfer contractions in both directions through the ambient face poset.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/MarkCofaceNerve.categorical_aboveMarks_iff_unionMarks_nullhomotopic`
- Truth anchor: `D5/S3/Topology/StableCategory/MarkCofaceNerve.hasCategoricalCover_double_subdivision_of_nerve`
- Truth anchor: `D5/S3/Topology/StableCategory/MarkCofaceNerve.mem_cofacetNerve_iff_common_cofacet`
- Dependency: [D5/S3/Topology/StableCategory/ExceptionalEdgeCover](ExceptionalEdgeCover.md)
