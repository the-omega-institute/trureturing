# Exact Cartesian axial chart and cap slab

## Abstract

Exact Cartesian axial chart and cap slab

**Theorem 1.1 (The true tangent metric in Cartesian coordinates).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_velocity_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_velocity_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original physical parameterization has this exact Lorentz velocity pairing.

**Theorem 1.2 (Native metric determinant equals one).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_gram_det_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_gram_det_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The axial and normal tangent columns are orthogonal in the indicated entries, with unit Gram determinant including at the axis.

**Theorem 1.3 (Exact polar cut pairing).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_polar_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_polar_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual chart and its axial polar vector give the stated hyperbolic sine factor.

**Theorem 1.4 (The future sheet has an explicit Cartesian inverse).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_sheet_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_sheet_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal chart recovers each future unit Lorentz point from the logarithmic axial coordinate and its two normal coordinates.

**Theorem 1.5 (Exact inverse axial readout).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_axis_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_axis_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reading the logarithmic axial coordinate recovers the original coordinate at every normal radius.

**Definition 1.6 (A global bijective Cartesian chart).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.futureSheetEquiv`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.futureSheetEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual parameterization is equivalent to the full future sheet, by the two inverse identities. This is a set equivalence, not yet a global manifold topology theorem.

**Theorem 1.7 (The two cap cuts select exactly an axial slab).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.cap_slab_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.cap_slab_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both oriented polar inequalities pull back to the stated pair of axial inequalities, independently of the normal coordinates.

**Definition 1.8 (Global Cartesian equivalence of the closed physical slab).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.axialSlabEquiv`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.axialSlabEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full future-sheet equivalence restricts to the exact cut region, with unrestricted normal coordinates and the axis included.

**Definition 1.9 (Physical slab rotation as a genuine bijection).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A normal-plane rotation of unit cosine-sine coordinates transports through the chart to a bijection of the physical slab.

**Theorem 1.10 (The transported rotation is the actual ambient normal-plane operation).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On every point of the physical slab the transported bijection fixes time and axial components and rotates exactly the literal two normal coordinates.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_axis_readout`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_gram_det_one`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_polar_pairing`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_sheet_inverse`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_velocity_pairing`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.axialSlabEquiv`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.cap_slab_pullback`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.futureSheetEquiv`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation_formula`
- Dependency: [D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume](CartesianEdgeVolume.md)
