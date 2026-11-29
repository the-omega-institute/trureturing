# Relative collapses of capped-cycle gluings

## Abstract

Tetrahedral gluings of capped cycles collapse to the initial tetrahedron. With an embedded block, the face poset has weak category one and stable category two. This family advances Question 6.3 independently of the general finite-space claim, which remains open.

**Theorem 1.1 (An attachment collapses relative to the old complex).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.exists_capped_cycle_attachment_collapse`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.exists_capped_cycle_attachment_collapse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

For a cycle length at least six and divisible by three, embed the capped cycle with its tetrahedral gate in the old complex and fresh vertices off the gate. First toggle a pivot on each nonentering cap while preserving its tip edge. Then toggle the common centre in the gate on the remaining exterior faces.

**Theorem 1.2 (A capped-cycle gluing collapses onto its initial tetrahedron).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.exists_capped_cycle_gluing_collapse`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.exists_capped_cycle_gluing_collapse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Append the relative attachment sequences in reverse gluing order. The sequence ends at the simplex on the four initial vertices.

**Theorem 1.3 (The realization of a capped-cycle gluing is contractible).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_realization_of_capped_cycle_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_realization_of_capped_cycle_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The collapse gives a homotopy equivalence with the nonempty convex realization of the initial simplex.

**Theorem 1.4 (The face order complex is contractible).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_face_order_complex_of_capped_cycle_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_face_order_complex_of_capped_cycle_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Its realization is that of the barycentric subdivision. The barycentric realization homeomorphism transfers contractibility, giving weak category one for the face poset.

**Theorem 1.5 (With an embedded capped-cycle block, weak category is one and stable category is two).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_order_complex_and_stable_category_two_of_capped_cycle_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_order_complex_and_stable_category_two_of_capped_cycle_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

If the gluing contains an embedded capped cycle of length at least six and divisible by three, the joint conclusion gives contractibility of the realized face order complex and least cover size two among all ordinary subdivision depths.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_face_order_complex_of_capped_cycle_gluing`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_order_complex_and_stable_category_two_of_capped_cycle_gluing`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.contractible_realization_of_capped_cycle_gluing`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.exists_capped_cycle_attachment_collapse`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTreeCollapse.exists_capped_cycle_gluing_collapse`
- Dependency: [D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse](../../Geometry/RelativeCollapse/RelativeExteriorCollapse.md)
- Dependency: [D5/S3/Topology/BarycentricRealization](../BarycentricRealization.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleTree](CappedCycleTree.md)
