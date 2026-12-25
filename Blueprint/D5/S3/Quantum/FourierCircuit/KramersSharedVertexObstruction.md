# Kramers shared-vertex obstruction

## Abstract

Three permuted shared quaternionic Fourier vertices are incompatible with the two literal cyclic autocorrelations.

**Theorem 1.1 (Permuted shared quaternionic Fourier vertices contradict flatness).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSharedVertexObstruction.no_permuted_shared_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSharedVertexObstruction.no_permuted_shared_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the protected actual quaternion matrix embedding. The three sector transfers obey the left and right diagonal character transport laws, the two column lists are permutations, and both top-row components are nonzero. The finite order-three permutation dichotomy makes either the difference or the sum of the two character exponents constant. The corresponding literal cyclic complex autocorrelation cannot vanish, giving a contradiction. The rank-two physical alignment argument supplies the permutation and nonzero-component hypotheses separately; the native statement does not claim unrestricted antiunitary or MUB6 closure.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSharedVertexObstruction.no_permuted_shared_vertices`
- Dependency: [D5/S3/Quantum/Gauge/FiniteSpectralTripleSM](../Gauge/FiniteSpectralTripleSM.md)
