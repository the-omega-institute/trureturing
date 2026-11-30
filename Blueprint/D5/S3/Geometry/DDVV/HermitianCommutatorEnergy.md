# Local Hermitian matrix-unit commutator energies

## Abstract

Local Hermitian matrix-unit commutator energies

**Definition 1.1 (Normalized edge unit).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite decidable vertex index and a scalar q in a real normed division algebra with norm-preserving star, edgeUnit i j q is the sum of the matrix unit at (i,j) with entry q and that at (j,i) with entry star q, multiplied by the inverse square root of two.

**Theorem 1.2 (Raw Frobenius norm).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.frobenius_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.frobenius_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every square matrix over a normed division ring, the squared scoped Frobenius norm is the double sum of squared norms of its entries.

**Theorem 1.3 (Edge-unit norm).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct vertices i and j and any scalar q, the squared Frobenius norm of edgeUnit i j q equals the squared scalar norm of q.

**Theorem 1.4 (Orientation reversal).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every i, j and q, edgeUnit j i (star q) equals edgeUnit i j q.

**Theorem 1.5 (Incident diagonal).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.diagonal_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.diagonal_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct i and j, the squared norm of the commutator of the diagonal unit at i and edgeUnit i j q is the squared norm of q.

**Theorem 1.6 (Disjoint diagonal).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.diagonal_disjoint_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.diagonal_disjoint_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If i differs from both j and k, the diagonal unit at i commutes with edgeUnit j k q in squared Frobenius energy.

**Theorem 1.7 (Two entries on one edge).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.same_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.same_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For i distinct from j and any q and p, the squared commutator norm of edgeUnit i j q and edgeUnit i j p equals one quarter of the sum of the squared norms of q star(p) − p star(q) and star(q) p − star(p) q. The multiplication order is literal also for quaternions.

**Theorem 1.8 (Incident edges).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.incident_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.incident_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three pairwise distinct vertices i, j and k, the squared commutator norm of edgeUnit i j q and edgeUnit i k p is half the product of squared scalar norms.

**Theorem 1.9 (Disjoint edges).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.disjoint_edge_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.disjoint_edge_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If i and j each differ from k and l, the squared commutator norm of edgeUnit i j q and edgeUnit k l p is zero.

## References

- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.diagonal_disjoint_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.diagonal_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.disjoint_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit_reverse`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.edgeUnit_sq`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.frobenius_sq`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.incident_edge_energy`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianCommutatorEnergy.same_edge_energy`
