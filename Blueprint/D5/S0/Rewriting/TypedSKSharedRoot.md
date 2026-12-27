# A contraction inside the single control graph

## Abstract

The shared SK contraction reaches the restoration point by bounded one-bit steps.

At control label 129 the five registers have the selected redex layout. The two scans distinguish their callers using register three. The pending markers in register four count all remaining annotation trees as a group.

For K the argument and both annotations are cleared. For S the first argument is copied into two destinations. The retained copy is read again before the final argument. The last transfer puts the rewritten stream and its original surroundings in register zero.

**Theorem 1.1 (Progress and space through the shared contraction).**

Lean statement: `D5/S0/Rewriting/TypedSKSharedRoot.segment`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSharedRoot.segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every complete redex reaches control label 266 in one fewer instruction than the separate contraction controller. At that point all the auxiliary registers are empty. Each earlier instruction has a successor, and the length of each register is bounded by its initial length plus the steps so far.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKSharedRoot.segment`
- Dependency: [D5/S0/Rewriting/TypedSKSharedLoop](TypedSKSharedLoop.md)
