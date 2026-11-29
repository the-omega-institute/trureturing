# Permutation orbits of normalized cores

## Abstract

Permutation orbits of normalized cores

**Theorem 1.1 (core_permutations_complete).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.core_permutations_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.core_permutations_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

The permutation enumeration contains every relabelling of the last five core positions.

**Theorem 1.2 (orbit_mask_sound).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.orbit_mask_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.orbit_mask_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A bit set in the orbit mask certifies a relabelling of a representative core.

**Theorem 1.3 (test_bit_code_mask).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.test_bit_code_mask`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.test_bit_code_mask` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A bit of the mask is set exactly when its index occurs in the input list.

**Theorem 1.4 (orbit_codes_append).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.orbit_codes_append`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.orbit_codes_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

The orbit code list of concatenated representatives is the concatenation of the two orbit code lists.

**Theorem 1.5 (code_mask_append).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.code_mask_append`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.code_mask_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

The mask of two concatenated code lists is the bitwise union of their masks.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.code_mask_append`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.core_permutations_complete`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.orbit_codes_append`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.orbit_mask_sound`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage.test_bit_code_mask`
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/Encoding](Encoding.md)
