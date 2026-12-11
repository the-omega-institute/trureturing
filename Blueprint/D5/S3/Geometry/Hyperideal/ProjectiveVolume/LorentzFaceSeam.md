# Paired Lorentz face and polar seam

## Abstract

Paired Lorentz face and polar seam

**Theorem 1.1 (Matching Gram entries determine the entire tangential metric).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.matchedForm`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.matchedForm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand each tangent vector in the literal matched basis. Both bilinear evaluations become the same double sum.

**Theorem 1.2 (The reverse seam is the exact inverse).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.glue_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.glue_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tangential factor is inverted by the reverse face match and the signed normal coordinate changes sign twice.

**Theorem 1.3 (The unique signed-normal extension preserves the full ambient Gram form and normalized polar cuts).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.face_seam`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.face_seam` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the actual Lorentz model, the matched vertices lie in the orthogonal complement of the unit side normal. The unique extension to the ambient space maps that normal to the negative of the target outward normal. It preserves every matched polar functional after timelike normalization, so the matched cut signs and face-polar intersections are preserved.

This is a local seam extension with supplied face frames and unit normals. It does not assemble an edge return, a global quotient atlas, a volume-variation formula or a solution of the full CFMP problem.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.face_seam`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.glue_inverse`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.matchedForm`
