# The finite permutation orbit bound

## Abstract

On a finite ground type, the number of cycles of a permutation is at most the cardinality of the ground type, by surjectivity of the quotient map.

**Theorem 1.1 (The finite permutation orbit bound).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.orbitCount_le_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.orbitCount_le_card` (`✓ std3`). ∎

*Citation.* The Tau Ceti contributors (2026). *TauCeti, finite permutations and graph-connectivity prerequisites at d91980bdc255e6e50506be147ad9bcb88eb9fcc0*. URL: <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.

*Commentary.*

On a finite ground type, the number of cycles of a permutation is at most the cardinality of the ground type, by surjectivity of the quotient map.

**Definition 1.2 (Cycle orbit partition).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.orbitQuotientEquivCycleFactorsSumFixedPoints`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.orbitQuotientEquivCycleFactorsSumFixedPoints` (`✓ std3`).

*Citation.* The Tau Ceti contributors (2026). *TauCeti, finite permutations and graph-connectivity prerequisites at d91980bdc255e6e50506be147ad9bcb88eb9fcc0*. URL: <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.

*Commentary.*

The quotient of the ground type by the same-cycle relation is equivalent to the disjoint sum of the nontrivial cycle factors and the fixed points of the permutation.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.orbitCount_le_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.orbitQuotientEquivCycleFactorsSumFixedPoints`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Algebra/GroupAction/OrbitRelQuotient](../../../Algebra/GroupAction/OrbitRelQuotient.md)
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Basic](../Basic.md)
