# Actual small-cap owner word group 1

## Abstract

Exact literal owner floor words for actual owner indices 5 through 9.

**Theorem 1.1 (Five complete literal actual owner floor words).**

$$\left(\left(\left(ownerFloorWord\left(0, 2, List\left(48, 64, 75, 55, 58\right)\right) = List\left(663, 663, 663, 663, 663, 663, 663, 645, 645, 663\right) \land ownerFloorWord\left(0, 3, List\left(0, 3, 4\right)\right) = List\left(841, 1052, 1223, 1223, 1211, 1045\right)\right) \land ownerFloorWord\left(0, 3, List\left(1, 29, 41, 69, 45, 66, 72, 50, 47, 74, 61, 64, 59, 62, 60, 48, 51, 57, 78, 75, 67, 79, 71, 42, 77, 46, 70, 68, 63, 55, 53, 49, 5, 26, 32, 10, 7, 34, 21, 24, 19, 6, 30, 2, 37, 22, 20, 8, 11, 17, 38, 35, 27, 39, 31, 28, 23, 15, 13, 9\right)\right) = List\left(47, 57, 53, 53, 57, 57, 56, 56, 47, 47, 57, 57, 56, 56, 57, 57, 57, 53, 53, 57, 57, 54, 54, 53, 53, 57, 57, 57, 56, 53, 54, 57, 57, 57, 56, 56, 57, 54, 54, 57, 57, 57, 57, 57, 57, 53, 53, 56, 57, 57, 47, 47, 57, 57, 57, 53, 53, 54, 54, 57, 56, 56, 57, 57, 47, 47, 56, 56, 56, 56, 56, 56, 53, 53, 57, 57, 57, 53, 53, 57, 53, 53, 46, 46, 57, 47, 46, 56, 56, 56, 53, 53, 56, 53, 53, 57, 57, 57, 53, 53, 57, 53, 52, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 53, 53, 57, 56, 56, 57, 47\right)\right) \land ownerFloorWord\left(0, 3, List\left(12, 16, 14, 33, 36, 25, 18\right)\right) = List\left(479, 479, 473, 473, 472, 472, 473, 473, 472, 472, 473, 448, 453, 479\right)\right) \land ownerFloorWord\left(0, 3, List\left(40, 43, 44\right)\right) = List\left(1012, 1012, 1176, 1121, 1109, 1164\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup1.actual_owner_group1_words` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup1.actual_owner_group1_words`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate](CFMPActualSmallCapCertificate.md)
