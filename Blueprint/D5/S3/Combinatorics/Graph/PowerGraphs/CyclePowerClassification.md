# Maximizers of induced edges in powers of cycles

## Abstract

Sharp induced-edge counts and equality cases for powers of a cycle.

Vasilev's Theorem 1 establishes interval optimality. The next paragraph on printed page 79 asks which sets attain the maximum. The graph metricPower(n,s) joins distinct vertices of Fin n at cyclic distance at most s. For n at least two this agrees with the shortest-walk graph power of the cycle, using the separate two-vertex graph equality at n = 2. The function edgeCount counts unordered induced edges. The predicate IsCyclicInterval includes the empty set and the consecutive sets in modular order. Subtraction on counts and size parameters is natural-number subtraction.

**Theorem 1.1 (The count in the graph power).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 2 \le n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{card}\left(\operatorname{edgeSet}\left(\operatorname{induce}\left(\operatorname{graphPower}\left(\operatorname{cycleGraph}\left(n\right), s\right), \operatorname{toSet}\left(U\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_card_graphPower_edgeSet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The right-hand side is Nat.card of the induced shortest-walk graph power's undirected edge set. The equality uses the two-vertex graph correspondence at n = 2 and the general cyclic distance correspondence at n at least three.

**Theorem 1.2 (A noninterval loses at least one edge).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 0 < s \Rightarrow \left(2 \cdot s + 3 \le n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; s + 1 \le \operatorname{card}\left(U\right) \Rightarrow \left(s + 1 \le \operatorname{card}\left(U^{c}\right) \Rightarrow \left(\left(\neg \operatorname{IsCyclicInterval}\left(U\right)\right) \Rightarrow \operatorname{edgeCount}\left(n, s, U\right) \le s \cdot \operatorname{card}\left(U\right) - \operatorname{choose}\left(s + 1, 2\right) - 1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_le_interval_bound_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At order above 2s+3, keep four points alternating in color and remove a surplus point while preserving at least s+1 in each color. Relabeling the survivors in order can only shorten cyclic distances. The opposite color keeps its size and all old edges. Deficit is half the cut count on both colors, so it cannot increase at deletion. At order 2s+3 the complement graph is an odd cycle with step s+1. A clique of size s+1 has one gap of three and all other gaps of two in step order. Two steps give one backward step in the original order, forcing an interval. The coloring at this order retains the alternating quadruple, with two points of each color. The smaller color class therefore fails to be an interval and has a strictly larger deficit.

**Theorem 1.3 (Sharp interior bound and equality cases).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall k \in \mathbb{N},\; 0 < s \Rightarrow \left(2 \cdot s + 3 \le n \Rightarrow \left(s + 1 \le k \Rightarrow \left(s + 1 \le n - k \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(U\right) = k \Rightarrow \left(\operatorname{edgeCount}\left(n, s, U\right) \le s \cdot k - \operatorname{choose}\left(s + 1, 2\right) \land \left(\operatorname{edgeCount}\left(n, s, U\right) = s \cdot k - \operatorname{choose}\left(s + 1, 2\right) \Leftrightarrow \operatorname{IsCyclicInterval}\left(U\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.interior_edgeCount_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The complement has at least s+1 vertices. In forward interval coordinates, each difference d from one to s contributes k-d edges. The complement-size bound rules out extra edges from the way around the circle across the complement. The same count applies to intervals that wrap in the original coordinates. The strict deficit for a noninterval gives the reverse implication.

**Theorem 1.4 (Attainment at every interior size).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall k \in \mathbb{N},\; 0 < s \Rightarrow \left(2 \cdot s + 3 \le n \Rightarrow \left(s + 1 \le k \Rightarrow \left(s + 1 \le n - k \Rightarrow \left(\exists U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(U\right) = k \land \operatorname{edgeCount}\left(n, s, U\right) = s \cdot k - \operatorname{choose}\left(s + 1, 2\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.exists_interior_edgeCount_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The first k positions form a cyclic interval of cardinality k and attain the bound.

**Theorem 1.5 (Interior maximizers are intervals).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 0 < s \Rightarrow \left(2 \cdot s + 3 \le n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; s + 1 \le \operatorname{card}\left(U\right) \Rightarrow \left(s + 1 \le \operatorname{card}\left(U^{c}\right) \Rightarrow \left(\operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \operatorname{IsCyclicInterval}\left(U\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_isCyclicInterval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Attainment makes equality with the sharp bound equivalent to maximality among sets of the same size.

**Theorem 1.6 (The complete graph at short orders).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; n \le 2 \cdot s + 1 \Rightarrow \operatorname{metricPower}\left(n, s\right) = \operatorname{Top}\left(\operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.metricPower_eq_top_of_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Top denotes the complete simple graph on the displayed vertex type. Under this order bound the shorter separation between any two vertices is at most s.

**Theorem 1.7 (Edge count at short orders).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; n \le 2 \cdot s + 1 \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{choose}\left(\operatorname{card}\left(U\right), 2\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_choose_two_of_cycle_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Every unordered pair of distinct vertices in the set contributes an edge.

**Theorem 1.8 (Every set is optimal at short orders).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; n \le 2 \cdot s + 1 \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsEdgeMaximizer}\left(s, U\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_of_cycle_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The count in the complete graph depends only on cardinality.

**Theorem 1.9 (The pair-count upper bound).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{edgeCount}\left(n, s, U\right) \le \operatorname{choose}\left(\operatorname{card}\left(U\right), 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_le_choose_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Induced edges are unordered pairs of distinct selected vertices.

**Theorem 1.10 (Equality in the pair-count bound).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{choose}\left(\operatorname{card}\left(U\right), 2\right) \Leftrightarrow \operatorname{IsClique}\left(\operatorname{metricPower}\left(n, s\right), \operatorname{toSet}\left(U\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_choose_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Equality means that every pair of distinct selected vertices is adjacent. The expression toSet views the finset as a set of vertices.

**Theorem 1.11 (Short cyclic intervals are cliques).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsCyclicInterval}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) \le s + 1 \Rightarrow \operatorname{IsClique}\left(\operatorname{metricPower}\left(n, s\right), \operatorname{toSet}\left(U\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isClique_of_isCyclicInterval_of_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Two forward offsets in an interval of at most s+1 positions differ by at most s.

**Theorem 1.12 (Edge count of a short interval).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsCyclicInterval}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) \le s + 1 \Rightarrow \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{choose}\left(\operatorname{card}\left(U\right), 2\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_of_isCyclicInterval_of_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The short interval attains the pair-count bound.

**Theorem 1.13 (Maximizers at clique sizes).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(U\right) \le s + 1 \Rightarrow \left(\operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \operatorname{IsClique}\left(\operatorname{metricPower}\left(n, s\right), \operatorname{toSet}\left(U\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_isClique_of_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

An interval of the same size attains the pair-count bound, and equality characterizes cliques.

**Theorem 1.14 (Complementation preserves maximality).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 2 \cdot s < n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsEdgeMaximizer}\left(s, U^{c}\right) \Leftrightarrow \operatorname{IsEdgeMaximizer}\left(s, U\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_compl_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

For fixed size the induced-edge count is maximized exactly when the cut count is minimized. Complementation preserves the cut count and sends all sets of a given size bijectively to sets of the complementary size.

**Theorem 1.15 (Size of the smaller color).**

$$\forall n \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(\operatorname{smallerSide}\left(U\right)\right) = \operatorname{min}\left(\operatorname{card}\left(U\right), n - \operatorname{card}\left(U\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.card_smallerSide` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The smaller side is the original set in a tie.

**Theorem 1.16 (The smaller-side clique criterion).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 2 \cdot s < n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(\operatorname{smallerSide}\left(U\right)\right) \le s + 1 \Rightarrow \left(\operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \operatorname{IsClique}\left(\operatorname{metricPower}\left(n, s\right), \operatorname{toSet}\left(\operatorname{smallerSide}\left(U\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_smallerSide_isClique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Use the clique-size criterion on the smaller side. The two colors have equivalent maximality in the regular graph.

**Theorem 1.17 (Signed offsets at clique sizes).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 2 \cdot s < n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(\operatorname{smallerSide}\left(U\right)\right) \le s + 1 \Rightarrow \left(\operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \left(\operatorname{smallerSide}\left(U\right) = \emptyset \lor \operatorname{HasSignedOffsets}\left(s, \operatorname{smallerSide}\left(U\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_smallerSide_hasSignedOffsets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

For a nonempty smaller side, choose an anchor a and magnitude sets P and Q in {1,...,s} with card(P) + card(Q) equal to one less than the size of the smaller side. The vertices are a, the points a+p for p in P, and the points a-q for q in Q, computed modulo n. Under 2s < n the two sets of shifted vertices are disjoint, and P and Q may share magnitudes. Each opposite-sign pair p,q must satisfy p+q <= s or n-s <= p+q.

**Theorem 1.18 (Antipodal transversals at the middle size).**

$$\forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(2 \cdot s + 2\right)\right),\; \operatorname{card}\left(U\right) = s + 1 \Rightarrow \left(\operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \left(\forall x \in \operatorname{Fin}\left(2 \cdot s + 2\right),\; x \in U \Leftrightarrow \left(\neg \operatorname{antipode}\left(x\right) \in U\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_antipodal_transversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At order 2s+2, the shift by s+1 exchanges antipodal partners. The only missing edges between distinct vertices are the antipodal pairs. An optimal set of size s+1 is a clique and therefore takes exactly one point from each pair.

**Theorem 1.19 (Classification at every size for positive radius).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 0 < s \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \operatorname{ite}\left(n \le 2 \cdot s + 1, True, \operatorname{ite}\left(\operatorname{card}\left(\operatorname{smallerSide}\left(U\right)\right) \le s + 1, \operatorname{smallerSide}\left(U\right) = \emptyset \lor \operatorname{HasSignedOffsets}\left(s, \operatorname{smallerSide}\left(U\right)\right), \operatorname{IsCyclicInterval}\left(U\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Every set is optimal in the complete graph. At larger orders the smaller-side size decides which criterion applies. The signed-offset criterion includes an empty smaller side and applies at size s+1, where the interval criterion also holds for orders at least 2s+3.

**Theorem 1.20 (Classification in the shortest-walk graph power).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 2 \le n \Rightarrow \left(0 < s \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \left(\left(\forall V \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(V\right) = \operatorname{card}\left(U\right) \Rightarrow \operatorname{card}\left(\operatorname{edgeSet}\left(\operatorname{induce}\left(\operatorname{graphPower}\left(\operatorname{cycleGraph}\left(n\right), s\right), \operatorname{toSet}\left(V\right)\right)\right)\right) \le \operatorname{card}\left(\operatorname{edgeSet}\left(\operatorname{induce}\left(\operatorname{graphPower}\left(\operatorname{cycleGraph}\left(n\right), s\right), \operatorname{toSet}\left(U\right)\right)\right)\right)\right) \Leftrightarrow \operatorname{card}\left(\operatorname{edgeSet}\left(\operatorname{induce}\left(\operatorname{graphPower}\left(\operatorname{cycleGraph}\left(n\right), s\right), \operatorname{toSet}\left(U\right)\right)\right)\right) = \operatorname{maxEdgeCount}\left(n, s, \operatorname{card}\left(U\right)\right)\right) \land \left(\left(\forall V \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(V\right) = \operatorname{card}\left(U\right) \Rightarrow \operatorname{card}\left(\operatorname{edgeSet}\left(\operatorname{induce}\left(\operatorname{graphPower}\left(\operatorname{cycleGraph}\left(n\right), s\right), \operatorname{toSet}\left(V\right)\right)\right)\right) \le \operatorname{card}\left(\operatorname{edgeSet}\left(\operatorname{induce}\left(\operatorname{graphPower}\left(\operatorname{cycleGraph}\left(n\right), s\right), \operatorname{toSet}\left(U\right)\right)\right)\right)\right) \Leftrightarrow \operatorname{ite}\left(n \le 2 \cdot s + 1, True, \operatorname{ite}\left(\operatorname{card}\left(\operatorname{smallerSide}\left(U\right)\right) \le s + 1, \operatorname{smallerSide}\left(U\right) = \emptyset \lor \operatorname{HasSignedOffsets}\left(s, \operatorname{smallerSide}\left(U\right)\right), \operatorname{IsCyclicInterval}\left(U\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.graphPower_isEdgeMaximizer_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Among sets of the same size, maximality in graphPower of cycleGraph is equivalent both to attaining maxEdgeCount and to satisfying the stated complete, signed-offset, or cyclic-interval case. The count uses Nat.card of the induced undirected edge set.

**Theorem 1.21 (The maximum at every feasible size).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall k \in \mathbb{N},\; 0 < s \Rightarrow \left(k \le n \Rightarrow \left(\left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(U\right) = k \Rightarrow \operatorname{edgeCount}\left(n, s, U\right) \le \operatorname{maxEdgeCount}\left(n, s, k\right)\right) \land \left(\exists U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(U\right) = k \land \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{maxEdgeCount}\left(n, s, k\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.maxEdgeCount_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At order at most 2s+1 the value is choose(k,2). At larger orders, let m be the smaller of k and n-k. The value is sk minus the deficit, which is sm minus choose(m,2) for m at most s+1 and choose(s+1,2) for larger m.

**Theorem 1.22 (Maximality by the exact count).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 0 < s \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsEdgeMaximizer}\left(s, U\right) \Leftrightarrow \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{maxEdgeCount}\left(n, s, \operatorname{card}\left(U\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At the set's own size, the stated maximum bounds every competitor and is attained.

**Theorem 1.23 (Every cyclic interval attains the maximum).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 0 < s \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsCyclicInterval}\left(U\right) \Rightarrow \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{maxEdgeCount}\left(n, s, \operatorname{card}\left(U\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_maxEdgeCount_of_isCyclicInterval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

This holds for every positive radius, including the empty interval and long intervals with short complements. In the small-side case the smaller side is an interval and hence a clique. Together with the count correspondence this gives interval optimality in the shortest-walk graph power for n at least two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.card_smallerSide`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_card_graphPower_edgeSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_choose_two_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_choose_two_of_cycle_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_eq_maxEdgeCount_of_isCyclicInterval`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_le_choose_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_le_interval_bound_sub_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.edgeCount_of_isCyclicInterval_of_card_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.exists_interior_edgeCount_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.graphPower_isEdgeMaximizer_classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.interior_edgeCount_classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isClique_of_isCyclicInterval_of_card_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_compl_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_antipodal_transversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_isClique_of_card_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_isCyclicInterval`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_smallerSide_hasSignedOffsets`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_iff_smallerSide_isClique`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.isEdgeMaximizer_of_cycle_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.maxEdgeCount_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.metricPower_eq_top_of_le`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle](../Walks/MatchingCliqueCycle.md)
- Dependency: [D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct](../WellCoveredPowerCliqueProduct.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation](../ZeroForcing/GridPowerZeroForcingRefutation.md)
