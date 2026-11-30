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

A transverse mask passes the exterior row test exactly when it is a union of inclusion-minimal eigenvector supports. This reduction applies to the five-free-axis branch of Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.2 (Seven cube-action shapes characterize the transverse masks).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenOrbits.rowSupported_iff_orbit_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenOrbits.rowSupported_iff_orbit_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed Huang field is determined by its eight even-bank values. The finite certificate checks every assignment over the field of three elements and finds a representative image inside each nonzero support. Signed covariance transports witnesses along coordinate permutations and translations.

Apply the certificate to a least-support witness through each occupied bank. Its support equals the contained representative image by minimality. Conversely, an orbit image contained in the allowed set supplies an exterior row witness at each of its banks. The equivalence lets the thirteen-pure reduction reason about the transverse group action without enumerating nine-cube components.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenOrbits.rowSupported_iff_orbit_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport.exists_minimal_eigen_support`
