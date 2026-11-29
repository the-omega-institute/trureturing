# Alternating contacts under ordinary subdivision

## Abstract

Alternating contacts under ordinary subdivision

**Theorem 1.1 (Alternating contacts produce a nonexact cocycle).**

Lean statement: `D5/S3/Topology/StableCategory/AlternatingContactCocycle.exists_nonexact_of_alternating_contacts`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AlternatingContactCocycle.exists_nonexact_of_alternating_contacts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Use the zero potential on one region and the indicator of one component pair on the other. The edge values agree on the overlap. A global potential would give four incompatible equalities around the contacts.

**Theorem 1.2 (Edge cochain exactness survives ordinary subdivision).**

Lean statement: `D5/S3/Topology/StableCategory/AlternatingContactCocycle.exactness_iteratedAmbient`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AlternatingContactCocycle.exactness_iteratedAmbient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Read the old weight along each bisected edge. The triangle equations allow its two endpoint terms to be evaluated at any containing simplex. An old vertex potential then extends to a well-defined potential on every nonempty face.

**Theorem 1.3 (An exact complex excludes alternating component contacts).**

Lean statement: `D5/S3/Topology/StableCategory/AlternatingContactCocycle.no_alternating_contacts_of_exactness`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AlternatingContactCocycle.no_alternating_contacts_of_exactness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

A subcomplex cover assigns every triangle to a piece containing all its edges. The cochain witness and exactness contradict simultaneous component separation.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/AlternatingContactCocycle.exactness_iteratedAmbient`
- Truth anchor: `D5/S3/Topology/StableCategory/AlternatingContactCocycle.exists_nonexact_of_alternating_contacts`
- Truth anchor: `D5/S3/Topology/StableCategory/AlternatingContactCocycle.no_alternating_contacts_of_exactness`
- Dependency: [D5/S3/Topology/BarycentricBaseRigidity](../BarycentricBaseRigidity.md)
