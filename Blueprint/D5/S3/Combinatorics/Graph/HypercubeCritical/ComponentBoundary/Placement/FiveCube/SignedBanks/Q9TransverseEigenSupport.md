# Minimal transverse Huang eigenvector supports

## Abstract

Exterior cancellation is detected by inclusion-minimal Huang eigenvector supports.

**Theorem 1.1 (Every occupied bank has an inclusion-minimal eigenvector witness).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport.exists_minimal_eigen_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport.exists_minimal_eigen_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed adjacency of the transverse four-cube squares to one over the field of three elements. An exterior row witness and its image are supported on the same allowed set. Their sum is fixed by adjacency, and the difference becomes fixed after multiplication by the parity sign. At least one of these two fixed vectors detects the prescribed bank.

Choose a witness of least support size at that bank. If a smaller nonzero eigenvector is supported within it and misses the prescribed bank, subtraction of a scalar multiple cancels a shared nonzero coordinate while preserving the value at the prescribed bank. This contradicts the least support choice.

Thus a transverse mask passes the exterior row test exactly when it is a union of inclusion-minimal eigenvector supports. Cube symmetries act on these supports, allowing one support per orbit to specify a complete catalogue. This reduction applies to the five-free-axis branch of Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport.exists_minimal_eigen_support`
