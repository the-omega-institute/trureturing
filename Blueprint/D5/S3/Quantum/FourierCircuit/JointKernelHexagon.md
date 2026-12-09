# A joint hexagon obstruction for three sector kernel lines

## Abstract

A joint hexagon obstruction for three sector kernel lines

**Theorem 1.1 (One raw edge has an exact hexagon support bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.edge_hexagon_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.edge_hexagon_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three literal raw dots on one edge sum to zero. Their common absolute cap bounds each weighted edge evaluation by the cap times the difference between the largest and smallest weight. The bound is attained by the vertex with opposite extreme dots and a zero; at the sharp Heron radius the nonlinear constraints already contain all six vertices.

**Theorem 1.2 (The four original site kernel equations give the literal edge weights).**

Lean statement: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.weighted_kernel_equation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.weighted_kernel_equation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A freely chosen real dual vector is contracted with the four kernel equations of a unit-diagonal symmetric site Gram. Every edge coefficient is the sum of the two cross products of a kernel coordinate and a dual coordinate. This formula does not introduce joint diagonalization, nearly flat frame assumptions or a surrogate cross Gram.

**Theorem 1.3 (The six edges give one joint certificate across all sectors).**

Lean statement: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.joint_dual_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.joint_dual_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the exact support bounds over the six sites pairs. For arbitrary kernel frames, the written separation argument makes the family of dual tests complete for the convex edge relaxation, not for the underlying nonlinear physical problem.

**Theorem 1.4 (Three dense orthogonal kernel directions fail the joint test).**

Lean statement: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.dense_orthogonal_kernel_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.dense_orthogonal_kernel_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three explicit integer columns have common normalization 171 and come from a rational orthogonal frame. Each separately has a rational positive semidefinite rank-three completion of unit diagonal and small raw dots, as checked by exact replay. Nevertheless the three literal kernel equations together contradict the common six-edge zero-sum and cap conditions, already at eleven sixteenths. This is outside the near-Hadamard obstruction and is not a solution of unrestricted MUB-six.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.dense_orthogonal_kernel_gap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.edge_hexagon_support`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.joint_dual_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/JointKernelHexagon.weighted_kernel_equation`
