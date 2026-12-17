# Connected-Induced Incidence on Subdivided Stars

## Abstract

Intervals and center-containing prefixes give the rooted incidence polynomials of a finite spider.

Let L give the arm lengths. The center has no arm index, and a vertex of index i on arm a is at distance i+1 from the center. A connected induced subgraph is determined by its vertex set. For a rooted subgraph, the exponent in its incidence monomial is the number of vertices, including the root.

**Definition 1.1 (Spider vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertex type is the optional dependent sum of the finite arm coordinates. The absent value is the center.

**Definition 1.2 (Arm coordinate).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.arm`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.arm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indexed vertex is the present value containing the arm and its zero-based index.

**Definition 1.3 (Spider adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.spider`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.spider` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The center is adjacent to index zero of every nonempty arm. Two arm vertices are adjacent exactly when they have the same arm and consecutive indices.

**Definition 1.4 (Rooted connected induced sets).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.Rooted`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.Rooted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier is the subtype of finite vertex sets containing the root and inducing a connected graph.

**Definition 1.5 (Prefix sets).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.centered`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.centered` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set centered(p) contains the center together with the first p(a) vertices on each arm a. Each prefix length belongs to Fin(L(a)+1), so the prefix may be empty or the full arm.

**Theorem 1.6 (Center membership).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.center_mem_centered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.center_mem_centered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prefix tuple p, the center belongs to centered(p).

**Theorem 1.7 (Arm membership).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.arm_mem_centered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.arm_mem_centered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prefix tuple p and index j on arm a, the vertex at j belongs to centered(p) exactly when j.val is strictly less than (p(a)).val.

**Theorem 1.8 (Connectivity of prefixes).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.connected_centered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.connected_centered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every centered(p) induces a connected graph. From any included vertex, the entire path back to the center lies in its arm prefix.

**Definition 1.9 (The reconstruction family).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.daillyLengths`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.daillyLengths` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each natural number m, the three lengths in order are 1, 4, and 20m+7. Including the center gives 20m+13 vertices.

**Definition 1.10 (Finite geometric sum).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.geometricSum`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.geometricSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a semiring element x and natural n, sum x to the powers 0 through n−1. The empty sum is zero.

**Definition 1.11 (Rooted incidence polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite arm index type and a root r, sum X to the power |U| over all rooted connected induced vertex sets U. Its coefficient at order t counts the sets of that order through r.

**Theorem 1.12 (The two contributions at an arm vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial_arm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial_arm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite arm index type with decidable equality and an index i on arm a, put p=i.val+1 and h=L(a)−i.val. Write g(n) for the geometric sum at X. The incidence polynomial is X g(p)g(h) + X^(p+1)g(h) times the product of g(L(b)+1) over b distinct from a. The first term uses the independent ends of an interval through the vertex. The second uses the long enough prefix on a and independent prefixes on the other arms.

**Theorem 1.13 (Incidence at the center).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial_center`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial_center` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite arm index type, the center polynomial is X times the product of g(L(b)+1) over all arms b. Each rooted vertex set has a unique prefix tuple.

**Definition 1.14 (Arm tip).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.IsTip`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.IsTip` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The tip predicate holds at an arm index j exactly when j.val+1 equals that arm's length. It is false at the center.

**Theorem 1.15 (Single-vertex deletion).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.connected_erase_iff_tip`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.connected_erase_iff_tip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a three-arm spider with all lengths positive and any vertex v, the complement of v induces a connected graph exactly when v is a tip. Deleting an internal arm vertex separates its outer segment. Deleting the center separates the positive arms. Deleting a tip leaves a prefix on every arm.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.IsTip`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.Rooted`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.arm`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.arm_mem_centered`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.center_mem_centered`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.centered`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.connected_centered`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.connected_erase_iff_tip`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.daillyLengths`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.geometricSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial_arm`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.incidencePolynomial_center`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.spider`
