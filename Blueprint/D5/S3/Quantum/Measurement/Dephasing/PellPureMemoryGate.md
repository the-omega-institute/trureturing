# Sharp return probability

## Abstract

Finite-height pure memory and repeated Pell gate reads

The observer starts with a pure memory slot and the first data coordinate. The exact output data ray is (1,1). The book requests the arithmetic and measurement claims for this gate at https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407895165.

**Theorem 1.1 (Lower bound at any finite memory dimension).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.joint_gate_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.joint_gate_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Clearing the prepared output column at height H gives pairs of equal integer coordinates. Unit norm of that column makes twice the sum of their squares equal H squared. If every other slot had zero amplitude, this equality would rationalize the square root of two. At least one integer square outside the prepared slot contributes two over H squared to the miss probability.

**Theorem 1.2 (Two-use turn of the joint gate).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.gate_norm_and_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.gate_norm_and_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The memory numerator squares to its scalar norm and the data numerator squares to twice the quarter-turn matrix. The Pell relation makes the normalized gate rational and orthogonal. Two uses fix the memory and apply the quarter turn to the data.

**Theorem 1.3 (Pell family with least denominator).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.pell_family_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.pell_family_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive Pell parameters advance from (1,1) by (a,d) mapped to (3a+4d,2a+3d). Every entry clears at 2d, and one entry is 1/(2d). The gate has the required data ray and attains the miss bound at that height.

**Theorem 1.4 (Repeated projective reads).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.actual_schedule_miss`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.actual_schedule_miss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof follows the actual projected data branches. An even gap preserves the memory slot. An odd gap flips it with probability epsilon = 2/(2d)^2 for any data branch. Summing their unnormalized Born weights gives the binary transition on the memory marginal. For k odd gaps the miss is (1-(1-2 epsilon)^k)/2. At (a,d)=(7,5), a single gap of length two gives zero miss and two gaps of length one give 49/1250.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.actual_schedule_miss`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.gate_norm_and_square`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.joint_gate_lower`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.pell_family_attains`
- Dependency: [D5/S3/Geometry/Orthogonality/RationalHalfFidelity](../../../Geometry/Orthogonality/RationalHalfFidelity.md)
