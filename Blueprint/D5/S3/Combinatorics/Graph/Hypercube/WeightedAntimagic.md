# The Deng–Yu cube case

## Abstract

Weighted antimagic labelings of the three-dimensional cube.

**Theorem 1.1 (Every real weighting of the cube admits a separating labeling).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic.deng_yu_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic.deng_yu_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kecai Deng; Xiaowei Yu (2026). *Weighted antimagic labelings of graphs of minimum degree at least seven*. DOI: [10.48550/arXiv.2612.08507](https://doi.org/10.48550/arXiv.2612.08507). URL: <https://arxiv.org/pdf/2612.08507v1#page=3>.

*Commentary.*

For every real weight function on the eight Boolean vertices, there is a bijection from the twelve unordered cube edges to the integers 1 through 12. The weight at a vertex plus the sum of the labels of its incident edges is pairwise distinct across the vertices. This is the cube specialization of Deng–Yu Conjecture 1.3 in arXiv v1, page 3, as posed in [issue #43913](https://github.com/the-omega-institute/trureturing/issues/43913).

The three bits of each vertex index identify it with a vertex of the Boolean hypercube. The indexed edge table maps bijectively to the unordered one-bit adjacencies. Transport of the incidence sum counts each incident edge once.

Floor the real weights, subtract the floor at vertex zero, and reduce modulo 13. The certificate gives a legal labeling with eight distinct residues for every normalized weighting. Equality of two real scores would survive flooring because the added label sums are integers, and would then give a modular collision.

Six permutations of the cube axes transport vertices and labels together. Each nonzero scalar modulo 13 also permutes the legal labels, which represent the nonzero residues. Checked disjoint transitions cover all 28,561 four-digit prefixes with 495 representatives. The 2,197-bit suffix masks yield an actual row witness or use the checked zero-prefix certificate.

The theorem covers the three-dimensional cube. Conjecture 1.3 asks for the same property for every finite simple graph of minimum degree at least three.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic.deng_yu_cube`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube](../Hypercube.md)
