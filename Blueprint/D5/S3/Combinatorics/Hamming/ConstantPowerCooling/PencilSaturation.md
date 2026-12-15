# Summing replications over a pencil

## Abstract

Full points force zero intersection surplus at ten misses.

**Theorem 1.1 (A gap in block replication sums).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation.pencil_saturation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation.pencil_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A disjoint partner bounds the replication sum on a block by the block count plus nine. Summing over a full point forces equality on every incident block. Without a full point a block falls short by at least three. The total shortfall through the chosen point equals the intersection surplus, which is at most two. It must therefore vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation.pencil_saturation`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus](MateSurplus.md)
