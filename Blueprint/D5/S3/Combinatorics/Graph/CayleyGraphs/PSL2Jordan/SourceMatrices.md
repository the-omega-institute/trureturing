# The exact source matrices

## Abstract

The exact source matrices

**Definition 1.1 (The literal projective permutation sum).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite field F, sum the complex Kronecker products Φ(g) ⊗ Φ(k) over the distinct Section 2 connections (g,k). Each Φ(g) acts on the projective line by the column convention Φ(g)eₓ = e_{g·x}. This is the literal Section 3.1 matrix.

**Theorem 1.2 (Inverse pullback on columns).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q_mulVec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F and a complex-valued function f on projective pairs, the value of B_q f at (x,y) is the sum of f(g⁻¹·x,k⁻¹·y) over the distinct connections (g,k).

**Theorem 1.3 (Forward pullback for the transpose).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.forward_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.forward_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F and a complex-valued function f on projective pairs, the transposed B_q acts at (x,y) by summing f(g·x,k·y) over the distinct Section 2 connections (g,k).

**Theorem 1.4 (Coordinate swap).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.column_intertwines_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.column_intertwines_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F, pullback by swapping projective coordinates intertwines the transpose action with the column action of the complex B_q. The reindexing (g,k) ↦ (k⁻¹,g⁻¹) sends the first family to itself and exchanges the other two.

**Theorem 1.5 (The exact Cayley adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.orbitPullback_intertwines`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.orbitPullback_intertwines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F and any base pair on its projective line, pullback along its componentwise orbit map intertwines the complex transposed B_q with the exact Section 2 adjacency. The outgoing targets at u have the form v = cu for distinct connections c.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q_mulVec`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.column_intertwines_swap`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.forward_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.orbitPullback_intertwines`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42](../RazafimahatratraQuestion42.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/ZeroJordanChains](../../../../LinearAlgebra/Matrix/ZeroJordanChains.md)
