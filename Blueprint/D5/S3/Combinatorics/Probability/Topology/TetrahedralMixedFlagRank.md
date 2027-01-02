# Exact mixed tetrahedral flag dimensions

## Abstract

TetrahedralMixedFlagRank

The actual full 24-flag graph of a tetrahedron has two orientation halves, each an icosahedral conflict graph. Four small exact multicolor charts, reflection and disjoint interval composition construct arbitrary prescribed multiplicities p,q. The inherited all-r weighted projective lower bound on each sign and the actual six-flag face isometry give three independent dimensional lower bounds. Exact complex rectangular frame construction attains their maximum, proving the mixed orthogonal dimension law, not just an integer coloring. The paper-level arbitrary side-register block quantum marginal rank formula uses this theorem and the literal marginal isolation theorem; no general graph multiplicativity or quantum marginal classification is claimed.

**Definition 1.1 (pos index).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.posIndex`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.posIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the actual positive orientation flag labels into all 24 flags.

**Definition 1.2 (neg index).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negIndex`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the actual negative orientation flag labels into all 24 flags.

**Definition 1.3 (full corners).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullCorners`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullCorners` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal full ordered tetrahedron flags using outgoing and incoming edges.

**Definition 1.4 (full vertex).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullVertex`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Original full flag vertex label.

**Definition 1.5 (full edge).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullEdge`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Original full flag unordered edge.

**Definition 1.6 (full face).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullFace`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullFace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Original full flag unordered face.

**Definition 1.7 (full conflict).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullConflict`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullConflict` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual full flag intersection conflict condition.

**Theorem 1.8 (positive conflict iff).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.positive_conflict_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.positive_conflict_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive induced full graph exactly equals the prior native icosahedral conflict graph.

**Definition 1.9 (reflect index).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflectIndex`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflectIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual tetrahedron vertex transposition orientation-reversal relabeling.

**Theorem 1.10 (reflect involution).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reflection acts involutively on full flag labels.

**Theorem 1.11 (reflect sign).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reflection exchanges the positive and negative orientation halves.

**Theorem 1.12 (reflect conflict).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_conflict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_conflict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflection preserves full actual flag conflicts.

**Definition 1.13 (palette valid).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.PaletteValid`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.PaletteValid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Physical finite color coordinate sets with two rank multiplicities and shared-label disjointness.

**Definition 1.14 (palette10).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette10`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette10` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact endpoint four-color chart for multiplicities one and zero.

**Definition 1.15 (palette11).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette11`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette11` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact six-color chart with one coordinate for each orientation.

**Definition 1.16 (palette21).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette21`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette21` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact nine-color chart with multiplicities two and one.

**Definition 1.17 (palette31).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette31`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette31` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact twelve-color chart with multiplicities three and one.

**Theorem 1.18 (palette10 valid).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette10_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette10_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel finite certificate for the endpoint chart.

**Theorem 1.19 (palette11 valid).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette11_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette11_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel finite certificate for the balanced chart.

**Theorem 1.20 (palette21 valid).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette21_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette21_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel finite certificate for the two-to-one chart.

**Theorem 1.21 (palette31 valid).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette31_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette31_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel finite certificate for the three-to-one chart.

**Definition 1.22 (join palette).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.joinPalette`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.joinPalette` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Join two color charts by shifting into disjoint color intervals.

**Theorem 1.23 (palette join).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_join`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Valid palette ranks and color counts add under actual disjoint interval join.

**Theorem 1.24 (palette swap).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Orientation reflection exchanges palette rank multiplicities without increasing ambient dimension.

**Theorem 1.25 (palette repeat).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_repeat`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repeat a valid chart any finite number of times in disjoint intervals.

**Theorem 1.26 (exact palette upper).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.exact_palette_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.exact_palette_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every pair of natural ranks build a palette at the exact maximum of the three dimension bounds.

**Definition 1.27 (mixed family).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.MixedFamily`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.MixedFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual complex rectangular isometry families for both orientations, orthogonal on all original shared-label conflicts.

**Definition 1.28 (neg relabel).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negRelabel`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negRelabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Negative graph reflection index corresponding to positive icosahedral flags.

**Theorem 1.29 (negative conflict relabel).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negative_conflict_relabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negative_conflict_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reflected negative graph has exactly the positive graph adjacency.

**Definition 1.30 (face0index).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.face0Index`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.face0Index` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three original starting vertices of one actual tetrahedron face.

**Theorem 1.31 (pos face0 conflict).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.pos_face0_conflict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.pos_face0_conflict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct positive flags of the fixed face share its actual face label.

**Theorem 1.32 (neg face0 conflict).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.neg_face0_conflict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.neg_face0_conflict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct negative flags of the fixed face share its actual face label.

**Theorem 1.33 (cross face0 conflict).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.cross_face0_conflict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.cross_face0_conflict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive-negative pair from the fixed face shares the face label.

**Definition 1.34 (face concat).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.faceConcat`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.faceConcat` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Concatenate the six actual fixed-face frame blocks.

**Theorem 1.35 (face concat isometry).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.face_concat_isometry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.face_concat_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six full mixed-family face frames concatenate to a single isometry.

**Theorem 1.36 (mixed dimension lower).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.mixed_dimension_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.mixed_dimension_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual mixed orthogonal isometry family has dimension at least max(4p,4q,3(p+q)).

**Definition 1.37 (color slot).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.colorSlot`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.colorSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Enumerate a bounded finite actual palette as physical color coordinates.

**Theorem 1.38 (color slot mem).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.color_slot_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.color_slot_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every selected color is in the required actual palette.

**Theorem 1.39 (color slot injective).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.color_slot_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.color_slot_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct local outcome coordinates have distinct physical color slots.

**Definition 1.40 (palette frame).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.paletteFrame`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.paletteFrame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual coordinate isometry from one bounded finite palette.

**Theorem 1.41 (palette frame isometry).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_frame_isometry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_frame_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The palette coordinate frame has exact isometry Gram.

**Theorem 1.42 (disjoint palette frames).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.disjoint_palette_frames`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.disjoint_palette_frames` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Disjoint palettes yield actual orthogonal rectangular frames.

**Theorem 1.43 (mixed dimension upper).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.mixed_dimension_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.mixed_dimension_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Construct actual mixed complex isometry families at exactly max(4p,4q,3(p+q)).

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.MixedFamily`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.PaletteValid`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.colorSlot`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.color_slot_injective`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.color_slot_mem`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.cross_face0_conflict`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.disjoint_palette_frames`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.exact_palette_upper`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.face0Index`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.faceConcat`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.face_concat_isometry`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullConflict`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullCorners`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullEdge`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullFace`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.fullVertex`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.joinPalette`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.mixed_dimension_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.mixed_dimension_upper`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negIndex`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negRelabel`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.neg_face0_conflict`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.negative_conflict_relabel`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette10`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette10_valid`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette11`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette11_valid`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette21`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette21_valid`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette31`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette31_valid`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.paletteFrame`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_frame_isometry`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_join`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_repeat`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.palette_swap`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.posIndex`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.pos_face0_conflict`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.positive_conflict_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflectIndex`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_conflict`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_involution`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank.reflect_sign`
- Dependency: [D5/S3/Combinatorics/Probability/Topology/TetrahedralIcosahedralRank](TetrahedralIcosahedralRank.md)
