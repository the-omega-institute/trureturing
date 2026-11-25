# The paired syndrome forces signed squared energy at least 48

## Abstract

The paired syndrome forces signed squared energy at least 48.

**Theorem 1.1 (The paired syndrome forces signed squared energy at least 48).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction.paired_energy_ge_48_native`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction.paired_energy_ge_48_native` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The odd coefficients form the paired syndrome and the signed adjacency rows are divisible by four.

Put unit signs on the sixteen syndrome sites. The two-neighbor structure and Huang's squared operator identity give exactly 32 nonzero rows. Each requires a correction. An exterior correction reaches at most four rows and costs at least four units of energy. An interior correction reaches at most eight rows and costs at least eight. Counting the rows gives the bound.

**Theorem 1.2 (The paired syndrome excludes the order-72 signed fold).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction.no_paired_fold_at_order_72`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction.no_paired_fold_at_order_72` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For twelve even dimers and forty-eight singletons, the signed fold and disjoint supports force sixteen units of even singleton energy. The paired syndrome forces at least twenty-four.

For Hong–Wu–Xia, Section 7, Problem 2, this excludes the paired-syndrome branch for every count of the odd singleton contacts. https://arxiv.org/html/2610.09483v1#Thmproblem2

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction.no_paired_fold_at_order_72`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction.paired_energy_ge_48_native`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9SignedAxialFold](../ComponentBoundary/Q9SignedAxialFold.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedWeightSixteenSyndrome](Q9PairedWeightSixteenSyndrome.md)
