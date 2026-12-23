# The first exact case of Shah's Question 6.1

## Abstract

The ordinary Ramsey number of an octagon with five leaves at a single vertex is seventeen.

**Theorem 1.1 (The exact Ramsey number).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact.ramsey_seventeen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact.ramsey_seventeen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Acknowledgement.* Richard M. Low and Ardak Kapbasov (2026). *Diagonal graph Ramsey numbers of even cycles with pendant edges*. URL: <https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=8>.

*Commentary.*

The least positive order at which every red-blue coloring of the complete graph contains an ordinary monochromatic copy of C₈⁵ is 17. An ordinary copy is an injective map preserving the eight cycle edges and the five edges from the root to the leaves. This is the pair n = 8 and k = 5 in Shah's Question 6.1.

The balanced argument handles red degree eight at every vertex. Otherwise, some vertex has degree at least nine in one color. The eight-by-six crossing yields a red path or blue octagon, reducing the unresolved configurations to eight-by-eight matrices. The admissible pairs of mark counts on and off the cycle are (4, 5), (4, 6), (4, 7), (5, 6), (4, 8), (5, 7), (6, 6), (7, 5), and (8, 4). The kernel checks the LRAT trace for the bipartite alternative and for each marked pair, together with the graph or order interpretation of every initial clause.

The two red eight-cliques with blue cross edges avoid the target on sixteen vertices. This is the lower coloring from Theorem 3.6 of Low and Kapbasov.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact.ramsey_seventeen`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite](Bipartite.md)
