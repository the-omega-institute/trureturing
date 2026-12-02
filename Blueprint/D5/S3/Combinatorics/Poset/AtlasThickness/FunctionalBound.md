# Dimension three and unbounded atlas thickness

## Abstract

Finite word posets of dimension three have unbounded plane atlas thickness.

**Theorem 1.1 (An explicit size and lower bound at every positive length).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.word_dimension_three_atlas_card_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.word_dimension_three_atlas_card_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural m, the length-m word poset has 6 to the power m elements, has a three-rank realizer, and has no realizer of any smaller size. Every atlas with k charts on this same poset satisfies 3 to the power m at most k times 2 to the power m. The integer lower bound on k is the ceiling of (3/2) to the power m. The cardinality comes from adjoining one of six letters at every step, and the atlas bound comes from the number of tight lower words each chart can cover.

**Theorem 1.2 (No function of dimension bounds atlas thickness).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.dimension_three_unbounded_atlas_thickness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.dimension_three_unbounded_atlas_thickness` (`✓ std3`). ∎

*Resolves.* `Problems/felsner-hodor-ortali-wolff-2026-atlas-thickness` (refuted) by `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.dimension_three_unbounded_atlas_thickness`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"felsner-hodor-ortali-wolff-2026-atlas-thickness","declaration_gid":"D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.dimension_three_unbounded_atlas_thickness","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stefan Felsner, Jędrzej Hodor, Giacomo Ortali, Alexander Wolff (2026). *Navigating Posets with Few Maps*. DOI: [10.48550/arXiv.2605.20877](https://doi.org/10.48550/arXiv.2605.20877). URL: <https://arxiv.org/html/2605.20877v3#S6.I1.i2>.

*Commentary.*

For every natural N, choose a positive word length m with N times 2 to the power m less than 3 to the power m. The proof uses m equal to twice N plus two. The resulting poset has 6 to the power m elements and exact order dimension three, and no family of at most N injective plane charts is an atlas on it.

Section 6 item 2 of Felsner, Hodor, Ortali and Wolff, arXiv:2605.20877v3, asks whether order dimension and atlas thickness are functionally equivalent. Theorem 1 bounds dimension by twice atlas thickness. In the reverse direction, a proposed function F would bound every dimension-three poset by F(3). Taking N equal to F(3) produces a counterexample. Atlas size is a finite minimum because one can use a chart for each word x, placing x at the origin, its strict successors at distinct points with both coordinates positive, and all other words at distinct points with both coordinates negative.

Fishburn's 1990 theorem in Thicknesses of Ordered Sets (DOI 10.1137/0403042) already gives dimension-three posets of unbounded partition thickness. The tight points of a chart induce a poset of dimension at most two by ordering each coordinate with ties broken increasingly by the other coordinate. Assigning each point to a chart where it is tight therefore bounds partition thickness by atlas thickness. The word construction gives an explicit size and exponential lower bound for every positive length. The priority of that quantitative bound is unverified.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.dimension_three_unbounded_atlas_thickness`
- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/FunctionalBound.word_dimension_three_atlas_card_bound`
- Dependency: [D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting](ChartCounting.md)
- Dependency: [D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower](DimensionLower.md)
- Dependency: [D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder](WordOrder.md)
