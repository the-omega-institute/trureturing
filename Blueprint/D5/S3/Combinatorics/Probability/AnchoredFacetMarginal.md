# Arbitrary face menu anchored decomposition

## Abstract

AnchoredFacetMarginal

**Theorem 1.1 (Coefficients invert reconstruction).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer tensor contrast transform and coefficient extraction invert each other for any additive commutative group.

**Theorem 1.2 (Reconstruction inverts coefficients).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.reconstruct_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.reconstruct_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite dependent-product table equals its explicit anchored contrast expansion.

**Theorem 1.3 (Unique contrast expansion).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every signed group-valued table has unique integral contrast coordinates.

**Theorem 1.4 (Coefficient is its literal support marginal).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficient_eq_support_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficient_eq_support_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every full assignment coefficient is the marginal at the coordinates where it differs from its anchor.

**Theorem 1.5 (Face projection keeps exactly supported coefficients).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_faceMarginal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_faceMarginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A coefficient survives exactly when its support lies inside the retained face.

**Theorem 1.6 (Marginal of the reconstructed table).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reconstructed marginal results by setting invisible coordinates to zero.

**Theorem 1.7 (Exact visibility for arbitrary menus).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.same_menu_iff_visible_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.same_menu_iff_visible_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two tables have the same selected face marginals exactly when every visible contrast agrees.

**Theorem 1.8 (Unique free invisible kernel).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_invisible_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_invisible_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arbitrary invisible additive-group coordinates uniquely parametrize zero-menu marginals.

**Theorem 1.9 (Face intersection composition).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_compose`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_compose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Successive anchored marginal operations equal the intersection marginal.

**Theorem 1.10 (Exact signed consistency lift).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.exists_joint_iff_menu_consistent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.exists_joint_iff_menu_consistent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A family of anchored face tables extends to a signed group-valued joint precisely when each lies on its face and pairwise intersection marginals agree.

**Theorem 1.11 (Actual face observations identify marginals).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_face_observation_eq_iff_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_face_observation_eq_iff_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every positive sampling horizon, nonnegative hidden tables have equal separate singleton face experiments iff their literal face marginals coincide.

**Theorem 1.12 (Exact actual menu observation visibility).**

Lean statement: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_menu_observations_eq_iff_visible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_menu_observations_eq_iff_visible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All separate positive-horizon face observations agree precisely on visible anchored contrast coordinates.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_face_observation_eq_iff_marginal`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_menu_observations_eq_iff_visible`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficient_eq_support_marginal`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_faceMarginal`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_reconstruct`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_invisible_coordinates`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_reconstruct`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.exists_joint_iff_menu_consistent`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_compose`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_reconstruct`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.reconstruct_coefficients`
- Truth anchor: `D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.same_menu_iff_visible_coefficients`
- Dependency: [D5/S3/Combinatorics/Probability/FacetMarginal](FacetMarginal.md)
