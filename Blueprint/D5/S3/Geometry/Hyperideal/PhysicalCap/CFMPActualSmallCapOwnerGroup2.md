# Actual small-cap owner word group 2

## Abstract

Exact literal owner floor words for actual owner indices 10 through 14.

**Theorem 1.1 (Five complete literal actual owner floor words).**

$$\left(\left(\left(ownerFloorWord\left(0, 3, List\left(52, 56, 54, 73, 76, 65, 58\right)\right) = List\left(477, 477, 471, 471, 477, 477, 471, 471, 477, 477, 471, 445, 452, 477\right) \land ownerFloorWord\left(1, 2, List\left(0, 10, 29, 6, 19, 39\right)\right) = List\left(389, 508, 608, 610, 577, 576, 508, 515, 584, 584, 616, 517\right)\right) \land ownerFloorWord\left(1, 2, List\left(1, 16, 2, 30, 38, 28, 22, 24, 5, 18, 32, 33, 12, 23, 34, 21, 26, 35, 3, 37, 7, 4, 31, 25, 8, 11, 36, 27, 15, 17, 13, 14, 9, 20\right)\right) = List\left(83, 99, 99, 83, 83, 100, 100, 100, 100, 100, 100, 98, 93, 94, 94, 94, 83, 83, 94, 93, 99, 99, 99, 100, 100, 100, 100, 100, 100, 100, 100, 98, 98, 98, 93, 94, 100, 98, 98, 100, 94, 93, 99, 100, 100, 99, 99, 100, 94, 94, 100, 98, 98, 98, 98, 100, 94, 93, 93, 93, 99, 98, 98, 100, 100, 99, 99, 83\right)\right) \land ownerFloorWord\left(1, 2, List\left(40, 50, 69, 46, 59, 79\right)\right) = List\left(492, 492, 588, 581, 581, 588, 492, 492, 555, 555, 588, 588\right)\right) \land ownerFloorWord\left(1, 2, List\left(41, 56, 42, 70, 78, 68, 62, 64, 45, 58, 72, 73, 52, 63, 74, 61, 66, 75, 43, 77, 47, 44, 71, 65, 48, 51, 76, 67, 55, 57, 53, 54, 49, 60\right)\right) = List\left(99, 98, 98, 98, 92, 93, 99, 99, 99, 99, 99, 99, 99, 99, 93, 93, 82, 82, 93, 92, 98, 98, 98, 99, 99, 99, 93, 93, 93, 93, 99, 99, 99, 99, 93, 93, 99, 99, 99, 99, 99, 98, 92, 93, 99, 98, 98, 99, 93, 93, 99, 99, 99, 99, 99, 99, 93, 92, 98, 98, 98, 99, 99, 99, 99, 98, 98, 99\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup2.actual_owner_group2_words` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup2.actual_owner_group2_words`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate](CFMPActualSmallCapCertificate.md)
