# A sharp lower-face cone deficit

## Abstract

A sharp lower-face cone deficit

**Theorem 1.1 (The positive raw-length box has a sharp lower cosine envelope).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed opposite cap controls the worst possible true angle even if the four adjacent raw lengths are unbounded above. The numerator factors against the product of the two adjacent side sums; each diagonal cofactor is bounded by the square of its side sum times the common target factor.

**Theorem 1.2 (The lower envelope is attained on the closed box).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put the four adjacent coordinates at one and the opposite coordinate at the cap. The equality belongs to the closed algebraic domain and does not assert a nondegenerate tetrahedron at that corner.

**Theorem 1.3 (A shared explicit positive lower face is strictly below a full turn).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.shared_lower_face_sum_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.shared_lower_face_sum_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With opposite cap three, sine doubling converts the bound to a strict dyadic angle inequality. The sector list can reuse coordinates and can be empty. At index nine the coordinate is one plus one over 262144, and at most 1024 sectors are allowed. No statement about simultaneous gluing or fixed-carrier incidence is implicit.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.shared_lower_face_sum_lt`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower_attained`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner](CFMPPhysicalCorner.md)
