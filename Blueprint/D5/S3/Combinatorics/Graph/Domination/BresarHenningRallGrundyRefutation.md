# Grundy total domination in bipartite graphs without four-cycles

## Abstract

Prime-field incidence graphs have sublinear Grundy total domination number.

**Definition 1.1 (The uniform lower bound in Question 1).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.claim` (`✓ std3`).

*Citation.* Boštjan Brešar, Michael A. Henning, Douglas F. Rall (2016). *Total dominating sequences in graphs*. DOI: [10.1016/j.disc.2016.01.017](https://doi.org/10.1016/j.disc.2016.01.017). URL: <https://arxiv.org/abs/1601.07525>.

*Commentary.*

Question 1 in §9 of arXiv:1601.07525v1 asks for a positive constant c such that every finite bipartite graph with no four-cycles and minimum degree at least two has Grundy total domination number at least c times its order. In a legal sequence the vertices are distinct, and from the second vertex onward each has an open neighbor outside the earlier neighborhoods. A total dominating sequence also covers every vertex by its open neighborhoods. The parameter is the maximum length of such a sequence.

**Theorem 1.2 (Prime-field incidence graphs give a negative answer).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/bresar-henning-rall-2016-grundy-total-domination` (refuted) by `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bresar-henning-rall-2016-grundy-total-domination","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Boštjan Brešar, Michael A. Henning, Douglas F. Rall (2016). *Total dominating sequences in graphs*. DOI: [10.1016/j.disc.2016.01.017](https://doi.org/10.1016/j.disc.2016.01.017). URL: <https://arxiv.org/abs/1601.07525>.

*Acknowledgement.* Le Anh Vinh (2011). *The Szemerédi–Trotter type theorem and the sum-product estimate in finite fields*. DOI: [10.1016/j.ejc.2011.06.008](https://doi.org/10.1016/j.ejc.2011.06.008). URL: <https://doi.org/10.1016/j.ejc.2011.06.008>.

*Acknowledgement.* Stefaan De Winter, Jeroen Schillewaert, Jacques Verstraete (2012). *Large incidence-free sets in geometries*. DOI: [10.37236/2831](https://doi.org/10.37236/2831). URL: <https://doi.org/10.37236/2831>.

*Commentary.*

Use points and nonvertical lines over the field with prime order p. The graph has two parts of size p², degree p everywhere, and no four-cycles. The absence of isolated vertices supplies a witness for the first vertex of a legal sequence.

Within each part, split the chosen vertices into a prefix and its suffix. The suffix has distinct fresh neighbors, none adjacent to the prefix. Double counting the first two occupancy moments bounds the product of the two rectangle sizes by p²(p − 1). Splitting both parts in half gives M² ≤ 16p³ for every legal length M, including the attained maximum among total dominating sequences. For each c > 0, any prime p > 4/c² supplies a graph with maximum length strictly below c times its order.

Vinh’s 2011 affine incidence estimate already implies the negative answer through the same sequence reduction. Theorem 3 of De Winter, Schillewaert and Verstraete gives an independent implication using projective incidence graphs. The formal proof derives the affine rectangle bound directly.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/SubQuorum/C4RepresentativeBounds](../SubQuorum/C4RepresentativeBounds.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/AffinePlaneLines](../../../Geometry/FiniteGeometry/AffinePlaneLines.md)
