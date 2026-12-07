# Binary tetrahedral genus-two trace

## Abstract

The signed finite state sum for the genus-two pants and transport equations.

Double a pair of pants and use the path through seam zero as the tree edge. Its holonomy is the identity. The two seam products are read in the same cyclic order, with the back seam values conjugated by the connecting paths. The transport equations for the simultaneous seam rotation and squared twists relate consecutive seams by front-time conjugation and insert the square of the target seam into the connecting path.

Write g for the initial seam and u and v for the front and back time values. The first two transport steps reconstruct both remaining seams and paths. The two pants products require the cube of gu to equal the cube of u and the cube of gv to equal the cube of v. The first equality closes the seam cycle. The last path equation requires the cube of v to be the inverse sixth power of g times the cube of u. These equations give a bijection with the original based assignments in any group.

For the binary tetrahedral group, the order-three action cycles i, j and k in the quaternion group. The phase rule uses the product of the two quaternion quotient coordinates on the lifted seams. In the quaternion fibre case each seam contributes once. Otherwise a quaternion seam contributes its three cyclic conjugates and a seam outside the quaternion subgroup contributes its cube.

**Theorem 1.1 (Negative phase and generation).**

Lean statement: `D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_and_generation`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_and_generation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every assignment satisfying the pants and transport equations, the parity is one exactly when the initial seam is a noncentral quaternion. For such a seam the front time projects nontrivially to the cyclic quotient. Products of powers of the first two seams and the front time give all 24 elements, so the assignment is surjective.

**Theorem 1.2 (Based counts and normalized traces).**

Lean statement: `D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_counts_and_traces`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_counts_and_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either sign, the cardinality of the original based solutions equals the finite count on triples. There are 456 positive and 192 negative assignments. Dividing the total and signed difference by 24 gives 27 and 11, respectively. The finite calculation takes the mapping-torus presentation and lifted-seam rule as its topological inputs.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_and_generation`
- Truth anchor: `D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_counts_and_traces`
- Dependency: [D5/S3/HomologicalAlgebra/BarnesWallQ8CohomologyDetector](BarnesWallQ8CohomologyDetector.md)
