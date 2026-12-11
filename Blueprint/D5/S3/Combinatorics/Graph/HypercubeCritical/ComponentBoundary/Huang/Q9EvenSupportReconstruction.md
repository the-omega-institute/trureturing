# Reconstructing the odd half of the nine-cube

## Abstract

An exact parity reduction for coherent ternary Huang eigenfunctions

**Theorem 1.1 (The odd rows characterize the unique completion).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9EvenSupportReconstruction.even_support_reconstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9EvenSupportReconstruction.even_support_reconstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give each even vertex the value minus one, zero, or one, and let e denote the resulting function extended by zero. At each odd vertex, add the values of its even neighbors with the Huang edge signs.

A coherent ternary eigenfunction with eigenvalue three extends e exactly when each odd row either cancels or has three nonzero terms of one sign. The unique extension is e plus Ae divided by three, where A is the signed Huang operator. The odd condition makes this division exact in the integers. Applying A to three times the extension uses A squared equal to nine times the identity and gives the eigen-equations on both parities.

Coherence forces each nonzero odd vertex to have three supported neighbors. When an odd vertex has only five eligible even neighbors, a zero row has zero, two, or four supported neighbors, and a nonzero row fixes the odd vertex value as the common sign. This is the local rule used to recover the weight-five layer of rooted supports in the nine-cube problem.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9EvenSupportReconstruction.even_support_reconstruction`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
- Narrative reference: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
