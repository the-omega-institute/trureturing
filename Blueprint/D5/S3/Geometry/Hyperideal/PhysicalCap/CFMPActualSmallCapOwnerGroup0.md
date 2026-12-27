# Actual small-cap owner word group 0

## Abstract

Exact literal owner floor words for actual owner indices 0 through 4.

**Theorem 1.1 (Five complete literal actual owner floor words).**

$$\left(\left(\left(ownerFloorWord\left(0, 1, List\left(0, 1, 2\right)\right) = List\left(946, 1135, 1178, 1178, 1167, 991\right) \land ownerFloorWord\left(0, 1, List\left(3, 15, 29, 14, 25, 36, 39, 34, 28, 11, 24, 6, 20, 37, 7, 13, 41, 68, 51, 64, 46, 60, 77, 47, 53, 45, 75, 73, 49, 56, 50, 70, 44, 78, 71, 59, 66, 67, 62, 72, 48, 52, 61, 63, 57, 58, 43, 55, 69, 54, 65, 76, 79, 74, 42, 40, 5, 35, 33, 9, 16, 10, 30, 4, 38, 31, 19, 26, 27, 22, 32, 8, 12, 21, 23, 17, 18\right)\right) = List\left(36, 42, 42, 44, 42, 40, 42, 42, 42, 42, 42, 43, 42, 42, 44, 44, 44, 44, 44, 42, 42, 44, 41, 41, 43, 43, 43, 43, 44, 44, 43, 43, 44, 44, 44, 44, 44, 42, 42, 44, 42, 42, 43, 43, 44, 44, 44, 44, 43, 43, 44, 42, 42, 43, 42, 43, 44, 43, 42, 43, 42, 42, 44, 36, 35, 43, 44, 44, 44, 41, 40, 42, 44, 44, 44, 44, 44, 44, 43, 41, 42, 43, 43, 44, 44, 41, 41, 44, 43, 40, 41, 37, 37, 42, 42, 44, 42, 40, 43, 43, 42, 42, 43, 44, 42, 40, 41, 41, 41, 36, 34, 42, 44, 42, 41, 42, 42, 43, 44, 43, 42, 43, 41, 41, 44, 36, 35, 43, 44, 44, 44, 44, 42, 42, 43, 43, 43, 43, 43, 43, 43, 41, 42, 43, 43, 44, 44, 44, 44, 44, 43, 40, 41, 36\right)\right) \land ownerFloorWord\left(0, 2, List\left(0, 30, 31, 36, 22, 6, 26, 33, 21, 27, 29, 20, 2, 4, 19, 34, 23, 28, 32, 9, 37, 13, 25, 12, 17, 41, 50, 54, 56, 40, 70, 71, 76, 62, 46, 66, 73, 61, 67, 69, 60, 68, 72, 49, 77, 53, 65, 52, 57, 45, 43, 47, 78, 51, 79, 5, 3, 7, 38, 11, 39, 1, 10, 14, 16\right)\right) = List\left(30, 43, 53, 53, 53, 51, 51, 53, 50, 50, 43, 43, 53, 51, 51, 53, 53, 53, 53, 53, 48, 48, 53, 44, 44, 43, 43, 53, 48, 48, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 51, 51, 51, 51, 53, 50, 50, 53, 53, 51, 49, 51, 51, 51, 44, 35, 43, 53, 53, 53, 51, 51, 53, 53, 53, 43, 43, 53, 51, 51, 53, 53, 53, 53, 53, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 51, 51, 51, 51, 53, 53, 53, 44, 36, 44, 53, 53, 53, 53, 53, 53, 53, 51, 51, 44, 36, 43, 53, 50, 50, 53, 53, 53, 53, 50, 42, 44, 53, 50, 49, 51, 51, 51, 40\right)\right) \land ownerFloorWord\left(0, 2, List\left(8, 24, 35, 15, 18\right)\right) = List\left(663, 663, 663, 663, 663, 663, 663, 645, 645, 663\right)\right) \land ownerFloorWord\left(0, 2, List\left(42, 44, 59, 74, 63\right)\right) = List\left(686, 577, 577, 686, 660, 660, 686, 686, 686, 686\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup0.actual_owner_group0_words` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup0.actual_owner_group0_words`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate](CFMPActualSmallCapCertificate.md)
