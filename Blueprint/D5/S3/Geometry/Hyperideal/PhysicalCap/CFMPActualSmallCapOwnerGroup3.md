# Actual small-cap owner word group 3

## Abstract

Exact literal owner floor words for actual owner indices 15 through 19.

**Theorem 1.1 (Five complete literal actual owner floor words).**

$$\left(\left(\left(ownerFloorWord\left(1, 3, List\left(0, 18, 8, 28, 21, 11, 23, 3, 30, 1, 15, 7, 39, 38, 5, 19, 24, 31, 34, 12, 9\right)\right) = List\left(94, 125, 161, 161, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 136, 136, 166, 138, 138, 166, 166, 166, 157, 150, 158, 166, 166, 166, 137, 131, 150, 157, 166, 166, 166, 166, 166, 166, 161, 161, 166, 135\right) \land ownerFloorWord\left(1, 3, List\left(2, 20, 32, 16, 29, 13, 33, 25, 17, 4\right)\right) = List\left(291, 349, 349, 349, 349, 349, 340, 323, 315, 330, 349, 349, 340, 340, 340, 340, 330, 330, 287, 239\right)\right) \land ownerFloorWord\left(1, 3, List\left(6, 10, 37, 27, 36, 14, 35, 26, 22\right)\right) = List\left(302, 302, 364, 381, 381, 381, 381, 381, 371, 371, 371, 371, 381, 381, 381, 381, 361, 344\right)\right) \land ownerFloorWord\left(1, 3, List\left(40, 58, 48, 68, 61, 51, 63, 43, 70, 41, 55, 47, 79, 78, 45, 59, 67, 76, 54, 75, 66, 62, 46, 50, 77, 64, 71, 74, 52, 49\right)\right) = List\left(82, 87, 110, 110, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 94, 94, 113, 113, 113, 113, 113, 113, 113, 109, 109, 113, 113, 113, 94, 90, 109, 113, 113, 113, 110, 110, 110, 110, 113, 113, 113, 113, 113, 109, 90, 90, 109, 113, 113, 113, 113, 113, 113, 113, 113, 113, 110, 110, 113, 109\right)\right) \land ownerFloorWord\left(1, 3, List\left(42, 60, 72, 56, 69, 53, 73, 65, 57, 44\right)\right) = List\left(339, 339, 339, 339, 339, 339, 330, 315, 325, 339, 339, 339, 330, 330, 330, 330, 339, 339, 283, 283\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup3.actual_owner_group3_words` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup3.actual_owner_group3_words`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate](CFMPActualSmallCapCertificate.md)
