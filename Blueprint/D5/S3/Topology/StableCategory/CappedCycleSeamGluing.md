# Capped-cycle gluing along conical seams

## Abstract

Exact category of successive capped-cycle gluings along conical seams

**Definition 1.1 (Gluings start from a singleton and count the attachments).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.Gluing`

*Formalization.* `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.Gluing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

At each step, embed a capped cycle of length at least six and divisible by three. The support contains all vertices shared with the old complex and a centre belonging to every cap whose tip edge lies in the support. The old complex contains all supported faces of the enlarged core, including those from these caps. The index counts an arbitrary finite succession of such steps.

**Theorem 1.2 (A compatible attachment collapses onto the old complex).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.exists_attachment_collapse`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.exists_attachment_collapse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Apply the capped conical collapse to the enlarged core. The remaining tip edges are private marks, and their cofaces lie in their own caps. The seam supplies the old augmented traces at the chosen centre.

**Theorem 1.3 (A successive gluing collapses to its initial singleton).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.exists_gluing_collapse`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.exists_gluing_collapse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Apply the relative collapse at the last attachment and append the collapse of the earlier complex. The zero-step sequence is reflexive.

**Theorem 1.4 (Two categorical sets cover the second ordinary subdivision).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.two_cover_of_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.two_cover_of_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The chosen centre connects each incoming block to the old face poset. Extend the categorical partition along each seam, retaining a lower colour class containing all singletons, and apply the double-subdivision cover theorem.

**Theorem 1.5 (The realized face order complex is contractible).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.contractible_face_order_complex`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.contractible_face_order_complex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The collapse to a singleton gives contractibility of the original realization. The barycentric realization homeomorphism transfers it to the face order complex.

**Theorem 1.6 (Positive successions have weak category one and stable category two).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.weak_category_one_and_stable_category_two`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.weak_category_one_and_stable_category_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

For every positive finite succession satisfying the seam conditions, the realized face order complex is contractible. Every face has at most five vertices and an embedded capped cycle enforces the two-set lower bound at every ordinary subdivision depth. The second subdivision attains this bound.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.Gluing`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.contractible_face_order_complex`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.exists_attachment_collapse`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.exists_gluing_collapse`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.two_cover_of_gluing`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSeamGluing.weak_category_one_and_stable_category_two`
- Dependency: [D5/S3/Geometry/RelativeCollapse/CappedConicalCollapse](../../Geometry/RelativeCollapse/CappedConicalCollapse.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleSharedMarks](CappedCycleSharedMarks.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleTreeCollapse](CappedCycleTreeCollapse.md)
