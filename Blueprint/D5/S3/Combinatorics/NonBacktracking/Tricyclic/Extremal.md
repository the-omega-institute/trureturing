# Tricyclic maximizers of the edge-space Kemeny constant

## Abstract

The directed-edge nonbacktracking Kemeny constant has a unique maximizing simple graph up to isomorphism at each tricyclic order.

The graph is finite, connected and simple with minimum degree at least two and m = n + 2 edges. The walk chooses uniformly among nonreversing successor darts. The Kemeny constant uses the uniform average of mean first-hitting times with zero self-hitting time, as in equations (2.3)–(2.4) of Wei Li, Wensheng Sun and Yujun Yang, *Extremal problems for nonbacktracking Kemeny's constant*. The question in §6 for fixed cyclomatic numbers greater than three remains open here. https://arxiv.org/pdf/2612.12817v1#page=22

**Theorem 1.1 (Sharp bound and all equality graphs).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The class is empty for n < 4. At every admissible order a graph attains the bound exactly when it is isomorphic to the indicated realization.

**Theorem 1.2 (Three balanced cycles attached to a common hub).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.large_extremal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.large_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 10 the maximizing graph consists of three disjoint cycles and one extra hub. A single bridge joins the hub to one vertex of each cycle. The cycle lengths sum to n − 1, are at least three and differ by at most one. Permuting the lengths among the arms does not change the isomorphism class.

**Theorem 1.3 (Exact value for n at least ten).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.largeKemenyMaximum_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.largeKemenyMaximum_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound is (55m² − 99m − 27 − 10ε)/(18m), where m = n + 2 and ε is zero when 3 divides m − 3 and one otherwise.

**Theorem 1.4 (Exact small-order maximizing graphs).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.small_extremal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.small_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At orders 4, 5, 6, 7, 8 and 9 the maxima are respectively 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22. Each value is attained by exactly one isomorphism class.

The six graphs in order are K₄. Two triangles with one shared vertex and one edge between their nonshared vertices. Two disjoint triangles with two edges from one vertex of the first to two vertices of the second. A triangle joined by a bridge to a degree-three vertex of a diamond. A four-cycle joined in the same way to a diamond. Three disjoint triangles with two bridges from the same vertex of one triangle to one vertex of each other triangle.

**Theorem 1.5 (The bound is attained at each admissible order).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The listed subdivisions are connected simple graphs with the required vertex count, edge count and minimum degree. Their directed-edge first-hitting constants equal the sharp bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.largeKemenyMaximum_formula`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.large_extremal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.small_extremal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction](GraphReconstruction.md)
