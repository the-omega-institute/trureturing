# Explicit Hermitian commutator tensor count

## Abstract

Explicit Hermitian commutator tensor count

**Definition 1.1 (Normalized edge unit).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.edgeUnit`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.edgeUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite decidable vertex index and a scalar q in a real normed division algebra with norm-preserving star, edgeUnit i j q is the sum of the matrix unit at (i,j) with entry q and that at (j,i) with entry star q, multiplied by the inverse square root of two.

**Theorem 1.2 (Raw Frobenius norm).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.frobenius_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.frobenius_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every square matrix over a normed division ring, the squared scoped Frobenius norm is the double sum of squared norms of its entries.

**Theorem 1.3 (Orientation reversal).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.edgeUnit_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.edgeUnit_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every i, j and q, edgeUnit j i (star q) equals edgeUnit i j q.

**Theorem 1.4 (Incident diagonal).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.diagonal_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.diagonal_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct i and j, the squared norm of the commutator of the diagonal unit at i and edgeUnit i j q is the squared norm of q.

**Theorem 1.5 (Disjoint diagonal).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.diagonal_disjoint_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.diagonal_disjoint_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If i differs from both j and k, the diagonal unit at i commutes with edgeUnit j k q in squared Frobenius energy.

**Theorem 1.6 (Two entries on one edge).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.same_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.same_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For i distinct from j and any q and p, the squared commutator norm of edgeUnit i j q and edgeUnit i j p equals one quarter of the sum of the squared norms of q star(p) − p star(q) and star(q) p − star(p) q. The multiplication order is literal also for quaternions.

**Theorem 1.7 (Incident edges).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.incident_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.incident_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three pairwise distinct vertices i, j and k, the squared commutator norm of edgeUnit i j q and edgeUnit i k p is half the product of squared scalar norms.

**Theorem 1.8 (Disjoint edges).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.disjoint_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.disjoint_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If i and j each differ from k and l, the squared commutator norm of edgeUnit i j q and edgeUnit k l p is zero.

**Definition 1.9 (Strict upper triangle).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.Edge`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.Edge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any linearly ordered index type A, Edge A consists of the pairs (i,j) with i strictly less than j.

**Definition 1.10 (Matrix-unit coordinates).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.UnitIndex`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.UnitIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For linearly ordered A and scalar coordinate type K, UnitIndex A K is the disjoint sum of A and Edge A × K.

**Definition 1.11 (Indexed Hermitian units).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.matrixUnit`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.matrixUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a scalar family q indexed by K, matrixUnit q assigns a diagonal matrix unit with entry one to the first summand and edgeUnit with the given endpoints and scalar q k to the second.

**Theorem 1.12 (Number of coordinates).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.card_unitIndex`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.card_unitIndex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite linearly ordered A and finite K, the cardinality of UnitIndex A K is card A plus choose(card A,2) times card K.

**Theorem 1.13 (Ordered commutator tensor energy).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite linearly ordered vertex type A, finite scalar index K with decidable equality, a real normed division algebra with norm-preserving star and a scalar family q of norm-one elements, assume for distinct u and v the sum of squared norms of q(u) star(q(v)) − q(v) star(q(u)) and star(q(u)) q(v) − star(q(v)) q(u) equals eight. Then the sum of squared commutator norms over all ordered pairs of matrixUnit q is beta n(d−1), where beta=card K, n=card A, d=card(UnitIndex A K). Each diagonal row sums to beta(n−1). Each edge-unit row sums to beta n, by counting the edges at each endpoint and correcting the double incidence of the same edge.

## References

- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.Edge`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.UnitIndex`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.card_unitIndex`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.diagonal_disjoint_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.diagonal_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.disjoint_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.edgeUnit`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.edgeUnit_reverse`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.frobenius_sq`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.incident_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.matrixUnit`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.same_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy`
