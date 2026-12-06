# Pure clock states with a positive record kernel

## Abstract

When does a surviving path coherence imply entanglement with a clock?

**Definition 1.1 (State after discarding the record).**

Lean statement: `D5/S3/Quantum/Entanglement/PureMarkerPPT.joint`

*Formalization.* `D5/S3/Quantum/Entanglement/PureMarkerPPT.joint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The clock block at labels i and j is the corresponding record entry times the outer product of the two conditional clock kets. A trace-one record kernel and unit clock kets give a density operator.

**Definition 1.2 (Coinciding rays).**

Lean statement: `D5/S3/Quantum/Entanglement/PureMarkerPPT.SameRay`

*Formalization.* `D5/S3/Quantum/Entanglement/PureMarkerPPT.SameRay` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two nonzero clock vectors give the same pure state after normalization exactly when one is a nonzero complex multiple of the other.

**Definition 1.3 (Allowed record coherences).**

Lean statement: `D5/S3/Quantum/Entanglement/PureMarkerPPT.Mask`

*Formalization.* `D5/S3/Quantum/Entanglement/PureMarkerPPT.Mask` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every nonzero entry of the record kernel must join two paths whose clock vectors define the same ray.

**Theorem 1.4 (Positivity).**

Lean statement: `D5/S3/Quantum/Entanglement/PureMarkerPPT.joint_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/PureMarkerPPT.joint_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A controlled clock preparation maps each path basis vector to its path label tensored with its clock ket. Congruence of the record kernel by this map gives the joint positive operator.

**Theorem 1.5 (Positive partial transpose and separability).**

Lean statement: `D5/S3/Quantum/Entanglement/PureMarkerPPT.pure_marker_ppt_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/PureMarkerPPT.pure_marker_ppt_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The result holds for any finite path and clock dimensions, a positive record kernel and nonzero conditional vectors. The theorem transposes the path label. Full transposition preserves positivity and converts this to the owner’s clock partial transpose. A path-supported test vector has zero quadratic form on the clock partial transpose. Positivity then forces its entire image to vanish. This makes every two-coordinate minor of the joined clock vectors vanish. Conversely group the paths by clock ray; each group is a positive path block tensored with one pure clock projector. For the radar example all finite-width Gaussian overlaps are nonzero, so any two different occupied rays certify NPT. The Gaussian overlap calculation and the laboratory model are applications of the matrix theorem.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/PureMarkerPPT.Mask`
- Truth anchor: `D5/S3/Quantum/Entanglement/PureMarkerPPT.SameRay`
- Truth anchor: `D5/S3/Quantum/Entanglement/PureMarkerPPT.joint`
- Truth anchor: `D5/S3/Quantum/Entanglement/PureMarkerPPT.joint_positive`
- Truth anchor: `D5/S3/Quantum/Entanglement/PureMarkerPPT.pure_marker_ppt_iff`
