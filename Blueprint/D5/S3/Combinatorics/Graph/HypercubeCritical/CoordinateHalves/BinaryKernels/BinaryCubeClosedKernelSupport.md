# The parity lift and closed neighborhoods

## Abstract

Minimum binary closed kernel words in odd cubes

**Theorem 1.1 (Minimum supports in odd dimensions are closed neighborhoods).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryKernels/BinaryCubeClosedKernelSupport.minimum_closed_kernel_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryKernels/BinaryCubeClosedKernelSupport.minimum_closed_kernel_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In odd dimension n at least five, a nonzero binary word fixed by adjacency with support of size at most n + 1 has support exactly the closed neighborhood of a vertex.

Append each vertex's parity bit and extend the word by zero on the other parity shore. The lift preserves the weight and lies in the even-dimensional adjacency kernel. Dropping the new bit from its minimum neighbor shell adds the center to the original coordinate neighbors.

In the separated 126 + 132 branch of Hong, Wu and Xia's Problem 2, this identifies the eight odd Q2 fiber indices with one closed Q7 neighborhood whenever the projected binary word attains minimum weight.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryKernels/BinaryCubeClosedKernelSupport.minimum_closed_kernel_support`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryCubeKernelSupport](../BinaryCubeKernelSupport.md)
