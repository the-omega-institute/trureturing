# Full-star sign rigidity and the five-constant-edge obstruction

## Abstract

KramersFiveConstantAxialObstruction

**Theorem 1.1 (Every full constant axial star has three distinct projective sign labels and at most one low side).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction.full_star_low_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction.full_star_low_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal three-target star records the same-sign magnitude and chirp rigidity, the distinct-sign physical chirp gates, and consistent majority signs. Three identical projective labels would require three pairwise opposite chirps. Exactly two identical labels would require opposite branches of the same third-side gate, also impossible. For distinct labels the protected chirp gate has a strict negative upper bound when both squared axial values are below one third, so no pair can be low.

**Theorem 1.2 (Two full constant stars and the two common-edge triangles contradict the five reciprocal side laws).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction.five_constant_edge_no_go`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction.five_constant_edge_no_go` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two full-star anchors share their index-zero link and each joins the other two anchors. Their strict unbalanced reciprocal links reverse the low/high orientation. The latter two anchors satisfy the actual signed branch equation on their two constant triangle sides. Whichever orientation the shared edge has, exact reciprocal reversal and the low-pair obstruction force two low sides at one full star, contradicting the preceding theorem. The quaternion same-sign rigidity, unequal-sign resultant and actual triangle sign-frustration attachment are separate mathematical suppliers; this endpoint is the finite five-edge algebraic core, not unrestricted MUB6.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction.five_constant_edge_no_go`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction.full_star_low_bound`
- Dependency: [D5/S3/Quantum/FourierCircuit/Axial/KramersConstantAxialReciprocalObstruction](KramersConstantAxialReciprocalObstruction.md)
