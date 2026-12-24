# Product graphs of shape (L)

## Abstract

Two copies of a triangle times a clique yield a regular graph of shape (L) with a six-vertex cut.

**Theorem 1.1 (The regular product witness).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct.exists_product_shapeL`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct.exists_product_shapeL` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

For each integer s ≥ 3, there is a finite connected simple 2s-regular graph of shape (L) with vertex connectivity at most six.

Take two copies of the categorical product of a triangle and an s-vertex clique. Within each copy, join two vertices when both coordinates differ. Add six independent vertices indexed by a triangle coordinate and a bit. Each joins its entire triangle-coordinate fiber in both copies. Product vertices have degree 2(s − 1) + 2, and each independent vertex has degree 2s.

An internal edge has s − 2 common neighbors, and a crossing edge has zero. The product vertices are exactly the vertices incident to edges with s − 2 common neighbors, so the full automorphism group preserves them. Permutations of copies, triangle coordinates, clique coordinates and bit labels act transitively on each vertex part and each edge type. The shared boundary connects the copies, and deleting it separates them.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct.exists_product_shapeL`
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL](ShapeL.md)
