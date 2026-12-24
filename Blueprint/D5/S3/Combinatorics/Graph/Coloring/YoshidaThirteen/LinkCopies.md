# Monochromatic copies on thirteen vertices

## Abstract

A four-edge matching supplies two six-edge targets and a common five-edge link.

**Theorem 1.1 (The star with three disjoint edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.star_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.star_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Every red–blue coloring of the complete graph on thirteen vertices contains a monochromatic copy of a four-vertex star and three disjoint edges.

Start with a monochromatic four-edge matching. If a matched vertex has two unused neighbors in the matching color, they extend its pair to a star. Otherwise, each matched vertex misses at most one opposite-color neighbor among the five unused vertices. Choose six matched vertices. Three have a common opposite-color neighbor for the star. Each of the other three has at least three choices among the four unused vertices left, so Hall's theorem supplies three disjoint edges.

**Theorem 1.2 (Two three-vertex paths with two disjoint edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.paths_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.paths_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Every red–blue coloring of the complete graph on thirteen vertices contains a monochromatic copy of two three-vertex paths and two disjoint edges.

Join a matched pair to an unused vertex in the incidence relation if either endpoint reaches that vertex in the matching color. Two incidences with distinct pairs and distinct vertices give the two paths. In their absence all incidences lie in one row or one column. Removing that pair or vertex gives an opposite-color complete bipartite graph with at least six matched and four unused vertices. Place the two path centers and one endpoint of each disjoint edge on the four-vertex side.

**Theorem 1.3 (The common five-edge link).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.residual_after_degree_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.residual_after_degree_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

After deleting at most eleven edges and at most three edges incident to each vertex, one available color contains a three-vertex path and three disjoint edges.

Start with an available monochromatic four-edge matching. A same-color available edge from a matched vertex to an unused vertex extends one pair to the path. If there is no such edge, each unused vertex has at least five available opposite-color neighbors among the eight matched vertices. Choose four unused vertices. Ask for two distinct neighbors of the first and one of each of the other three. Hall's theorem supplies five distinct matched vertices because every request has at least five choices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.paths_ordinary`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.residual_after_degree_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies.star_ordinary`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching](../YoshidaFourMatching.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey](../YoshidaTargetRamsey.md)
