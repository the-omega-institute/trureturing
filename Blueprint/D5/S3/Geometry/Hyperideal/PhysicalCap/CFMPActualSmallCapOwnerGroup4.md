# Actual small-cap owner word group 4

## Abstract

Exact literal owner floor words for actual owner indices 20 through 24.

**Theorem 1.1 (Five complete literal actual owner floor words).**

$$\left(\left(\left(ownerFloorWord\left(2, 3, List\left(0, 5, 6\right)\right) = List\left(961, 1015, 1194, 1150, 1137, 1137\right) \land ownerFloorWord\left(2, 3, List\left(1, 27, 11, 12, 14, 26, 28, 34, 33, 31, 23, 35, 21, 8, 38, 24, 4, 16, 10, 3, 2, 9, 39, 30, 20, 18, 25, 15, 37, 36, 13, 32\right)\right) = List\left(106, 106, 105, 105, 106, 106, 103, 103, 102, 102, 105, 105, 106, 106, 106, 106, 102, 102, 106, 106, 106, 100, 99, 105, 106, 100, 100, 106, 106, 100, 100, 106, 87, 87, 102, 97, 100, 105, 87, 87, 105, 105, 106, 101, 101, 106, 106, 106, 105, 99, 98, 103, 102, 96, 100, 106, 105, 105, 102, 102, 105, 105, 105, 105\right)\right) \land ownerFloorWord\left(2, 3, List\left(7, 19, 22, 29, 17\right)\right) = List\left(676, 646, 646, 676, 666, 638, 639, 668, 668, 668\right)\right) \land ownerFloorWord\left(2, 3, List\left(40, 45, 46\right)\right) = List\left(970, 1017, 1181, 1142, 1142, 1142\right)\right) \land ownerFloorWord\left(2, 3, List\left(41, 67, 51, 52, 54, 66, 68, 74, 73, 71, 63, 75, 61, 48, 78, 64, 44, 56, 50, 43, 42, 49, 79, 70, 60, 58, 65, 55, 77, 62, 69, 57, 47, 59, 76, 53, 72\right)\right) = List\left(92, 92, 92, 92, 92, 92, 89, 89, 89, 89, 92, 92, 92, 87, 87, 92, 88, 88, 92, 87, 87, 87, 87, 92, 92, 87, 87, 92, 92, 87, 87, 87, 72, 76, 88, 84, 88, 92, 76, 72, 85, 91, 92, 88, 88, 92, 92, 92, 91, 86, 85, 89, 88, 83, 87, 92, 92, 92, 92, 88, 87, 91, 91, 91, 92, 84, 84, 92, 89, 89, 91, 91, 91, 91\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup4.actual_owner_group4_words` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup4.actual_owner_group4_words`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate](CFMPActualSmallCapCertificate.md)
