# Exact extremizers of the weighted parity rank cap

## Abstract

Exact extremizers of the weighted parity rank cap

**Theorem 1.1 (An entire sharp response-loss segment is attained).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the exact signed-shift and loss kernels of WeightedCircuitParity. Give every residual coordinate weight a+b and tune the shift so a chosen level evaluates in the interval from a-b through a. Every other level is outside both kernels. The two exact aggregate readouts therefore trace a continuous tight segment on any maximizing level.

**Theorem 1.2 (An entire winning level inside the kernel plateau attains the cap).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the unequal-weight problem, extend or restrict any other subset to the chosen level. The resulting signed-shift gap is at least twice the minimum weight per rank step. Opposite-parity contributions cancel on the tail, while off-level same-parity contributions vanish. The converse antichain rigidity argument is separate written work.

**Theorem 1.3 (Two extreme rank sums determine the exact plateau window).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_window`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the smallest and largest attainable weight sums at the selected rank are needed to test whether all its shifted arguments are on the plateau. This removes the subset scan from that witness check and does not presume a Bell routing optimum.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_window`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity](WeightedCircuitParity.md)
