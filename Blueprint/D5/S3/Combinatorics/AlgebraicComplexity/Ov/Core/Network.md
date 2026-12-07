# Networks

## Abstract

Networks

A tensor that is the value of a network is a restriction of the product of the wires on the edges of the network, wherever its vertices are placed. The paper uses special cases: in Lemma lem:exponents, that ⟨q⟩_uw is a restriction of ⟨q⟩_uv ⟨q⟩_vw, and the same for trees; and Lemma lem:hubs. The statements are about functions, not graphs: a vertex v has a table T v, a function of all labels, which is *local*: it depends only on the labels of the edges at v and on the indices held by the party of v.

**Theorem 1.1 (of_edges).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Network.of_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Network.of_edges` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Networks without other tensors: if s is the sum over all labels of the edges of the product of local tables, then s is a restriction of the product of the wires on the edges, at their places.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Network.of_edges`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Equi](Equi.md)
