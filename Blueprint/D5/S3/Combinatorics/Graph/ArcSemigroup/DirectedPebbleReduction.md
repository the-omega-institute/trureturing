# From undirected pebble motion to polynomial arc words

## Abstract

Arc word compression reduces to the undirected cubic pebble bound.

**Theorem 1.1 (Reversing one directed hole move).**

Lean statement: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.reverse_holeStep`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.reverse_holeStep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernhard Nebel (2024). *The Computational Complexity of Multi-Agent Pathfinding on Directed Graphs*. DOI: [10.1016/j.artint.2023.104063](https://doi.org/10.1016/j.artint.2023.104063). URL: <https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf>.

*Commentary.*

Let G be a directed graph on a finite vertex type with decidable equality and directed reachability between every ordered pair of vertices. For any label type and any legal HoleStep from f to g, there is a directed HoleStep walk from g back to f of length at most n², where n is the number of vertices. The theorem does not require the label type to be finite or the placements to be injective.

A simple directed cycle containing the prescribed arc has d ≤ n vertices. Starting from a vacancy, a sweep visits predecessors around the cycle, moving an occupied predecessor into the vacancy and skipping empty predecessors. The prescribed move starts the first sweep. Each sweep advances all occupied positions and their labels by one vertex. If k positions are occupied before the move, then k < d and the remaining part of d sweeps takes dk−1 moves. Every label returns to its exact initial position.

**Definition 1.2 (The bidirected graph).**

Lean statement: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.bidirected`

*Formalization.* `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.bidirected` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

View a simple undirected graph as a digraph with an arc in each direction of every edge. A HoleStep on this digraph moves a pebble along an edge to a vacant vertex when the placement is injective.

**Definition 1.3 (Uniform undirected cubic premise).**

Lean statement: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.UndirectedEqualOccupiedCubic`

*Formalization.* `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.UndirectedEqualOccupiedCubic` (`✓ std3`).

*Citation.* Daniel Kornhauser; Gary Miller; Paul Spirakis (1984). *Coordinating Pebble Motion on Graphs, the Diameter of Permutation Groups, and Applications*. DOI: [10.1109/SFCS.1984.715921](https://doi.org/10.1109/SFCS.1984.715921). URL: <https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf>.

*Commentary.*

One natural constant C must work for all vertex counts n and label counts p with 0 < p < n, all connected simple undirected graphs on Fin n, and all injective placements f and g of Fin p on that graph. If f and g have equal occupied sets and g is reachable from f by adjacent single-pebble moves into vacancies, there is such a walk to the exact labeled endpoint g of length at most Cn³. Intermediate occupied sets may vary.

Theorem 2 of Kornhauser, Miller and Spirakis, §2.4, p. 247, supplies this premise in the literature. Its upper bound applies to reachable labeled placements even when the two occupied sets differ.

**Theorem 1.4 (Conditional directed fifth-power bound).**

Lean statement: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.pebbleBound_of_undirected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.pebbleBound_of_undirected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernhard Nebel (2024). *The Computational Complexity of Multi-Agent Pathfinding on Directed Graphs*. DOI: [10.1016/j.artint.2023.104063](https://doi.org/10.1016/j.artint.2023.104063). URL: <https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf>.

*Acknowledgement.* Daniel Kornhauser; Gary Miller; Paul Spirakis (1984). *Coordinating Pebble Motion on Graphs, the Diameter of Permutation Groups, and Applications*. DOI: [10.1109/SFCS.1984.715921](https://doi.org/10.1109/SFCS.1984.715921). URL: <https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf>.

*Commentary.*

If C satisfies the undirected cubic premise, then PebbleBound (C+1) holds. For finite vertex and label types, a loopless strongly connected digraph, an injective starting placement and any endpoint reachable by directed HoleSteps, a walk between the exact placements has length at most (C+1)n⁵. Empty or full placements admit the zero-length walk to their only reachable endpoint.

In the underlying connected simple graph, align the target's occupied set with the source's. Each exchange from a surplus occupied site to a deficit follows a simple path, uses each edge once and preserves internal occupancy. There are at most n exchanges of length at most n−1. Apply the cubic bound to the aligned labeled target, then reverse the alignment to reach the original target. Each undirected step follows a directed arc or is the inverse of a legal move in the opposite direction. The square bound on reversal gives the fifth power.

**Theorem 1.5 (Conditional polynomial arc-word length).**

Lean statement: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter J. Cameron; Alonso Castillo-Ramirez; Maximilien Gadouleau; James D. Mitchell (2017). *Lengths of words in transformation semigroups generated by digraphs*. DOI: [10.1007/s10801-016-0703-9](https://doi.org/10.1007/s10801-016-0703-9). URL: <https://arxiv.org/abs/1602.00935v1>.

*Acknowledgement.* Bernhard Nebel (2024). *The Computational Complexity of Multi-Agent Pathfinding on Directed Graphs*. DOI: [10.1016/j.artint.2023.104063](https://doi.org/10.1016/j.artint.2023.104063). URL: <https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf>.

*Acknowledgement.* Daniel Kornhauser; Gary Miller; Paul Spirakis (1984). *Coordinating Pebble Motion on Graphs, the Diameter of Permutation Groups, and Applications*. DOI: [10.1109/SFCS.1984.715921](https://doi.org/10.1109/SFCS.1984.715921). URL: <https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf>.

*Commentary.*

If a uniform natural C satisfies UndirectedEqualOccupiedCubic C, then PolynomialWordLength holds. For every n ≥ 2, every loopless digraph on Fin n and every generated transformation f, a nonempty word of legal arcs evaluates left to right from the identity to the full map f. Combining the directed bound with PolynomialBound.polynomial_word_bound gives length at most (C+2)n⁷.

The undirected cubic diameter theorem remains an explicit premise in Lean. The sixth-power estimate from separately scheduling the intervals in each strongly connected component belongs to the paper argument.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.UndirectedEqualOccupiedCubic`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.bidirected`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.pebbleBound_of_undirected`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction.reverse_holeStep`
- Dependency: [D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound](PolynomialBound.md)
