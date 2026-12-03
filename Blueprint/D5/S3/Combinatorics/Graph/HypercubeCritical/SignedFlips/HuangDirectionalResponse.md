# Directional responses of the Huang operator

## Abstract

The exterior defect determines the directional response Gram deficit.

**Definition 1.1 (Shifted Huang operator).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.shifted`

*Formalization.* `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.shifted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the critical cube Q_(d²), the shifted operator is M = dI − H, where H is the ambient signed Huang adjacency.

**Theorem 1.2 (The exterior response Gram identity).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.exterior_response_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.exterior_response_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H f = d f and let a = d Γᵢ f − f and b = d Γⱼ f − f. Suppose u and v are supported on C and M u and M v agree with a and b on C. Then ⟨M u − a, M v − b⟩ = ⟨a,b⟩ − 2d ⟨u,b⟩.

The operator M is symmetric, M² = 2d M, and the coordinate anticommutators give M a = 2d a and M b = 2d b. Support of u and v reduces the internal pairings to the prescribed responses.

For a balanced regular support, switching identifies the compression of M with its graph Laplacian. The identity expresses the Gram deficit of Laplacian responses by vectors on the exterior.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.exterior_response_gram`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse.shifted`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCriticalSpectrum](../BalancedCriticalSpectrum.md)
