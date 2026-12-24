# Exact common decoding of literal cap-count fibres

## Abstract

Exact common decoding of literal cap-count fibres

**Theorem 1.1 (Finite rational reconstruction has an attained exact primal-dual optimum).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.exact_primal_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.exact_primal_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite threshold pivot determines all non-tied row choices. A rational interpolation on tied rows balances the two errors without an optimization oracle.

**Theorem 1.2 (Exact count marginal times conditional row equals original uniform word mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.factor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Empty comparison fibres fall back to the physical row and have zero marginal weight. Every nonempty fibre is used with its actual cardinality.

**Theorem 1.3 (The actual pinned signed words admit an exact count-preserving common minimax decoder).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_physical_count_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_physical_count_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two normalized laws are the protected literal shortfall fibre and its collision-free subfibre. Their equal optimal reconstruction risks attain the finite weighted distance dual. This does not assert impossibility of sampling either law independently.

**Theorem 1.4 (Shared cap-count rows have exact TV from their nested cardinalities).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_conditional_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_conditional_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty collision-free fibre, total variation is one minus its cardinality ratio inside the actual physical fibre. The sparse collision asymptotics are separate from these finite Lean statements.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.exact_primal_dual`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.factor`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_conditional_distance`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_physical_count_minimax`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit](DiamondCapLabelledDeficit.md)
