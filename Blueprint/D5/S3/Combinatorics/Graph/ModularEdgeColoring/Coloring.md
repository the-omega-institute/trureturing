# Modular colors and the bipartite lower bound

## Abstract

Modular colors and the bipartite lower bound

**Definition 1.1 (Spanning color subgraph).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.colorClass`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.colorClass` (`✓ std3`).

*Citation.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

The vertex set stays fixed. An unordered edge belongs to this subgraph precisely when its label is the specified color.

**Definition 1.2 (Modular edge coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.IsModularEdgeColoring`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.IsModularEdgeColoring` (`✓ std3`).

*Citation.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

Each local color degree is zero or congruent to one modulo the modulus.

**Theorem 1.3 (Color subgraphs lie in the original graph).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.colorClass_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.colorClass_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

Every edge in a color subgraph comes from the underlying graph.

**Theorem 1.4 (Sum of local color degrees).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.sum_color_degrees`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.sum_color_degrees` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

The fibers of the incident-edge label partition the neighbors of a vertex.

**Theorem 1.5 (Palette lower bound with independent parts).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.bipartite_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.bipartite_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chunqiang Guo, Baoyindureng Wu (2026). *Counterexamples to two conjectures on modular edge colorings of graphs*. DOI: [10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687). URL: <https://arxiv.org/abs/2608.10687v1>.

*Commentary.*

Let k be at least two and t be any natural number. Suppose the bipartition has parts X and Y of sizes 2k−t and 2k, with t vertices of degree 2k in X and all other vertices of the two parts of degree k. A modular edge coloring then needs at least k plus the ceiling term with numerator t(k−t) and denominator 2k−t, using natural subtraction. For 0 < t < k this is the bipartite case of Guo–Wu Lemma 3.1. The repository extends the bound to t = 0 and k ≤ t. The sharpness theorem uses 0 < t < k.

When t < k and the palette has fewer than 2k colors, the degree counts force exactly k colors at each vertex of X and Y. Each of the t high-degree vertices in X adds one heavy contribution of k to one color, and every color appearing at a vertex of Y contributes one to its degree there. Equality of the two color degree sums gives the column capacity on X. Summing the missing occurrences over the heavy colors yields the ceiling bound. A palette of at least 2k colors already meets the bound.

When k ≤ t, the numerator is zero. Since Y has 2k vertices, it contains a vertex of degree k. Each color contributes at most one there by the modular rule and the degree bound, so this vertex uses k distinct colors.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.IsModularEdgeColoring`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.bipartite_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.colorClass`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.colorClass_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.sum_color_degrees`
