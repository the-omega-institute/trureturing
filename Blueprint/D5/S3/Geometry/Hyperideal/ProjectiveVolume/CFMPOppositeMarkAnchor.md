# Anchors of actual opposite-mark components

## Abstract

CFMPOppositeMarkAnchor

**Definition 1.1 (Actual opposite-mark incidence).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.markedPair`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.markedPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A pair of marked owners is related when the two actual physical opposite slots of a tetrahedron realize those owners.

**Theorem 1.2 (Every covered component has a single-mark anchor).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_component_has_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_component_has_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the local opposite-mark condition and entirely unmarked coverage of every unmarked owner, every actual marked occurrence is connected through marked opposite pairs to an occurrence whose opposite owner is unmarked.

**Theorem 1.3 (Actual joint-kernel injection).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_marked_kernel_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_marked_kernel_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector vanishing on the unmarked owners and annihilated by each full marked-cell row is zero if every marked physical occurrence has a nonzero row coefficient. The actual opposite-mark anchors propagate zero through the quotient owner graph.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_component_has_anchor`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_marked_kernel_zero`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.markedPair`
- Dependency: [D5/S3/Geometry/Hyperideal/ActualCornerTransport](../ActualCornerTransport.md)
