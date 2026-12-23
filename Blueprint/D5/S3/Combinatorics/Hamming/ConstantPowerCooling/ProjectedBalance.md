# Centering the rows

## Abstract

Projected slope masses on the Fano plane.

**Theorem 1.1 (Additive separability).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance.projected_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance.projected_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose every ternary difference class of two distinct rows has total pair weight divisible by seven. Each nonempty class needs at least three positions. After subtracting row sums, a nonzero difference is constant on three positions of total weight seven and zero elsewhere. Ternary rigidity makes all centered rows equal. Each original entry is therefore its row sum plus a common column value.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance.projected_balance`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity](TernaryRigidity.md)
