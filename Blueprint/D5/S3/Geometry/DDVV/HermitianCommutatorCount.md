# Explicit Hermitian commutator tensor count

## Abstract

Explicit Hermitian commutator tensor count

**Definition 1.1 (Strict upper triangle).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.Edge`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.Edge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any linearly ordered index type A, Edge A consists of the pairs (i,j) with i strictly less than j.

**Definition 1.2 (Matrix-unit coordinates).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.UnitIndex`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.UnitIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For linearly ordered A and scalar coordinate type K, UnitIndex A K is the disjoint sum of A and Edge A × K.

**Definition 1.3 (Indexed Hermitian units).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.matrixUnit`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorCount.matrixUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a scalar family q indexed by K, matrixUnit q assigns a diagonal matrix unit with entry one to the first summand and edgeUnit with the given endpoints and scalar q k to the second.

**Theorem 1.4 (Number of coordinates).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.card_unitIndex`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.card_unitIndex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite linearly ordered A and finite K, the cardinality of UnitIndex A K is card A plus choose(card A,2) times card K.

**Theorem 1.5 (Ordered commutator tensor energy).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite linearly ordered vertex type A, finite scalar index K with decidable equality, a real normed division algebra with norm-preserving star and a scalar family q of norm-one elements, assume for distinct u and v the sum of squared norms of q(u) star(q(v)) − q(v) star(q(u)) and star(q(u)) q(v) − star(q(v)) q(u) equals eight. Then the sum of squared commutator norms over all ordered pairs of matrixUnit q is beta n(d−1), where beta=card K, n=card A, d=card(UnitIndex A K). Each diagonal row sums to beta(n−1). Each edge-unit row sums to beta n, by counting the edges at each endpoint and correcting the double incidence of the same edge.

## References

- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.Edge`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.UnitIndex`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.card_unitIndex`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.matrixUnit`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy`
- Dependency: [D5/S3/Geometry/DDVV/HermitianCommutatorEnergy](HermitianCommutatorEnergy.md)
