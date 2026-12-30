# Improved vertex denominators from the actual nonprimitive stripe presentation

## Abstract

CategoricalFareySmallVertexEnvelope

This producer keeps the actual minimal retained nonprimitive stripe rows and derives a full affine simplex of integral grid lifts with improved bounded heights. The denominator estimates use the original integer equations, not an abstract enumeration of possible vertex heights. The higher terminal dimension estimate and special two-dimensional small caps reduce the missing small Farey range to arithmetic and one geometric exceptional slice; no universal small-cap sufficiency is yet asserted by this module.

**Theorem 1.1 (Divided active-panel Cramer denominator).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.divided_panel_vertex_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.divided_panel_vertex_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale the actual real equations by a common multiple of signed row contents before applying integral Cramer to the divided nonsingular matrix.

**Theorem 1.2 (A common integral row-content multiplier).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least common multiple of the absolute row contents is positive, is divisible by each signed content in the integers, and divides their absolute product.

**Theorem 1.3 (Shared content divisor improves the multiplier).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm_shared_divisor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm_shared_divisor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If distinct contents share a factor at least two, the common multiplier divides the absolute product with that factor removed.

**Theorem 1.4 (Three small contents share a divisor).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.triple_shared_content`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.triple_shared_content` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite exact arithmetic check, after bounding each content by seven, proves a product below thirty cannot have three pairwise coprime factors at least two.

**Theorem 1.5 (Half determinant envelope for higher terminal dimension).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_panel_lcm_half`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_panel_lcm_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three distinct actual row indices furnish a shared content factor whenever the total product is below thirty; the multiplier is at most half that product.

**Theorem 1.6 (Actual divided vertex height cap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.nonprimitive_panel_vertex_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.nonprimitive_panel_vertex_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full determinant factors through the divided determinant and the row contents. Combining this identity with Cramer gives bounded height, improved by a factor two in the small higher-dimensional regime.

**Theorem 1.7 (Exact very small two-dimensional height choices).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_two_panel_vertex_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_two_panel_vertex_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At cap at most eight the chosen height is at most six. At most seven it is two or six; at most five it is exactly two. These heights come from the divided system, not from an assumed rational vertex.

**Theorem 1.8 (Retain the actual nonprimitive presentation).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.primitive_facet_or_retained_nonprimitive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.primitive_facet_or_retained_nonprimitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual minimal stripe presentation either yields a primitive relative-open facet, or all retained rows are nonzero and nonprimitive. Redundant rows are not mistaken for facets.

**Theorem 1.9 (Actual full affine simplex at improved heights).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.retained_nonprimitive_vertex_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.retained_nonprimitive_vertex_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transfer compactness and strictness to the actual retained rows, choose a full affine simplex and its independent tight row panels, factor those rows, and return literal original-stripe grid rays with the proven denominator bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.divided_panel_vertex_denominator`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.nonprimitive_panel_vertex_envelope`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.primitive_facet_or_retained_nonprimitive`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.retained_nonprimitive_vertex_envelope`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.row_content_lcm_shared_divisor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_panel_lcm_half`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.small_two_panel_vertex_envelope`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope.triple_shared_content`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor](../CategoricalFareyTerminalConductor.md)
