# Geometric kissing contacts of hexagonal packing walks

## Abstract

The real disk contact set is the image of the finite set of lower centres of the trace.

**Definition 1.1 (diskBelowTouching).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.diskBelowTouching`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.diskBelowTouching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Require the whole projection of the closed disk in the path interval, weak separation of every vertical slice and a common boundary point.

**Definition 1.2 (belowTouching).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.3 (belowTouching of higher contact).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_of_higher_contact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_of_higher_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.4 (belowTouching iff mem lowerCenters).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_iff_mem_lowerCenters`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_iff_mem_lowerCenters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Contact with an odd tangency vertex counts for the lower disk even when it owns no arc. The higher disk fails the separation condition.

**Theorem 1.5 (belowTouching iff overlap).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_iff_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_iff_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

For nonempty axis-to-axis traces one can equivalently require positive horizontal overlap and weak separation where the abscissae overlap. A disk meeting only the exterior start or finish abscissa is excluded.

**Theorem 1.6 (paper geometric contacts).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.paper_geometric_contacts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.paper_geometric_contacts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

For a nonempty trace from the origin to the axis, the lattice centre IDs satisfying belowTouching are exactly the deduplicated lower-centre IDs. Applying locate gives the real-plane set equality.

**Definition 1.7 (geometricContacts).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.8 (geometricContacts eq image).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts_eq_image`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts_eq_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The map (x,t) ↦ (x,√3 t) sends the deduplicated lower-centre IDs onto precisely the real-plane disk centres below the whole graph and touching it.

**Theorem 1.9 (locate injective).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.locate_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.locate_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.10 (geometricContacts ncard).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts_ncard`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts_ncard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The embedding of lattice IDs into the real plane is injective. The finite set of lower IDs therefore has the geometric kissing cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_iff_mem_lowerCenters`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_iff_overlap`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.belowTouching_of_higher_contact`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.diskBelowTouching`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts_eq_image`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.geometricContacts_ncard`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.locate_injective`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry.paper_geometric_contacts`
- Dependency: [D5/S3/Combinatorics/HexagonalCirclePacking/ArcGraph](ArcGraph.md)
- Dependency: [D5/S3/Combinatorics/HexagonalCirclePacking/TraceGrade](TraceGrade.md)
