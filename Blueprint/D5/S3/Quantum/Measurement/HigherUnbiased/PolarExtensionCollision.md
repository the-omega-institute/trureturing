# Actual polarized submodule extension intersections

## Abstract

Actual polarized submodule extension intersections

The geometric extension criterion for an elliptic spread uses two maximal singular subspaces with a nondegenerate cross pairing and directions in their common perpendicular. This module uses the mathlib bilinear orthogonal-submodule construction and proves their actual submodule intersection identity and disjointness equivalence. The actual maximal-singular-submodule property now supplies the cross annihilator theorem without assuming a perfect pairing. The identification of maximal rank with maximal singularity in the minus-type space, quotient-plane isometries and holonomy count remain in the written proof.

**Theorem 1.1 (Bilinear orthogonal complement is antitone).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.orth_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.orth_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector annihilating a larger submodule annihilates its submodule.

**Theorem 1.2 (Exact intersection of two polarized extensions).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.extension_intersection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.extension_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use actual sums and intersections of submodules, and nondegenerate cross pairings to remove the two base components.

**Theorem 1.3 (Actual collision equivalence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.collision_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.collision_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two extensions are disjoint precisely when their common-perpendicular direction submodules are disjoint.

**Theorem 1.4 (Totally singular submodules are polar-isotropic).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.singular_le_polar`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.singular_le_polar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual quadratic polarization identity on a sum of two singular vectors.

**Theorem 1.5 (Adjoining an orthogonal singular vector preserves singularity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.singular_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.singular_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the actual submodule sum and the quadratic value of a scalar multiple.

**Theorem 1.6 (Disjoint maximal singular members have zero cross annihilator).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.maximal_singular_cross_annihilator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.maximal_singular_cross_annihilator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A singular vector in the cross annihilator would extend the other maximal singular submodule; disjointness forces zero.

**Theorem 1.7 (Actual maximal singular quadratic-space collision equivalence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.maximal_singular_collision_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.maximal_singular_collision_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derive both cross annihilators and both isotropic facts from the quadratic-space hypotheses, then apply the intersection theorem.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.collision_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.extension_intersection`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.maximal_singular_collision_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.maximal_singular_cross_annihilator`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.orth_le`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.singular_extension`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.singular_le_polar`
