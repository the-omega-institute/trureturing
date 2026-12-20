# The ordinary strong index at order ten

## Abstract

The simple cubic graphs of order ten with ordinary strong index six form the isomorphism class represented by graph6 code IsPH@CYDO.

**Theorem 1.1 (The isomorphism classification).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.orderTen_strongIndex_eq_six_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.orderTen_strongIndex_eq_six_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a simple cubic graph on ten vertices the conflict graph has chromatic number six if and only if the graph is isomorphic to the representative with graph6 code IsPH@CYDO. Each of the 45 planted presentations has an explicit relabeling to a representative. Every representative with index seven has at most two independent triples in its conflict graph. A strong six-coloring would require at least three, since each class has size at most three and there are fifteen edges. The representatives of indices five and six have matching clique lower bounds and proper colorings.

**Theorem 1.2 (Connectedness and regularity).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.survivor_connected_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.survivor_connected_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Lean representative is connected and cubic. Its endpoint table uses the vertex labeling with graph6 code ICOedO[X?. Relabeling vertices 0 through 9 by 1, 8, 2, 5, 3, 7, 4, 0, 9, 6 respectively gives the code IsPH@CYDO.

**Theorem 1.3 (Reduction of the list-coloring question).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.orderTen_exclusion_iff_survivor_listColorable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.orderTen_exclusion_iff_survivor_listColorable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is no connected simple cubic graph on ten vertices with ordinary strong index six and list strong index greater than six if and only if the fifteen-vertex conflict graph of IsPH@CYDO is six-choosable. This is the order-ten case of the minimum-order question on pages 2 and 13 of Knor and Škrekovski, arXiv:2612.27530v1. <https://arxiv.org/abs/2612.27530v1>

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.orderTen_exclusion_iff_survivor_listColorable`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.orderTen_strongIndex_eq_six_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen.survivor_connected_cubic`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring](KnorStrongColoring.md)
