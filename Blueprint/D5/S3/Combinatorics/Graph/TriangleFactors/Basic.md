# Triangle factors and uniform blow-ups

## Abstract

Triangle factors and uniform independent blow-ups of simple graphs.

**Definition 1.1 (Triangle factor).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleFactors/Basic.HasTriangleFactor`

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleFactors/Basic.HasTriangleFactor` (`✓ std3`).

*Citation.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

A finite family of three-vertex cliques covers each vertex in exactly one member.

**Definition 1.2 (Uniform blow-up).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleFactors/Basic.blowUp`

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleFactors/Basic.blowUp` (`✓ std3`).

*Citation.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

Vertices are pairs of an original vertex and a clone index in Fin t. Pulling adjacency back along the first projection gives all edges between clones of adjacent vertices and keeps the clones of any one vertex independent.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/Basic.HasTriangleFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/Basic.blowUp`
