# Exact Eisenstein tower grade and balanced Smith arithmetic

## Abstract

GoldenEisensteinTower

**Theorem 1.1 (Uniformizer grade residue).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For i strictly below e, the grade e times v plus i has remainder i modulo e.

**Theorem 1.2 (Exact grade separation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two grades indexed by residues strictly below e can be equal only when their residue indices coincide.

**Theorem 1.3 (Positive coefficient grade floor).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A coefficient valuation at least one yields an integral grade at least e.

**Theorem 1.4 (Sharp grade floor equality).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive ramification degree, a bounded residue index and valuation at least one, equality at the grade floor holds exactly at index zero and valuation one.

**Theorem 1.5 (Exact balanced filtration layer).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_layer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_layer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b=e times a plus r with r less than e, the truncated layer length min(e,b−j times e) has the exact three-case value.

**Theorem 1.6 (Balanced exponent sum).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_exponent_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_exponent_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two adjacent Smith exponents with the stated multiplicities sum exactly to the uniformizer quotient length.

**Theorem 1.7 (Exact multiplicative lift prefix).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.below_lift_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.below_lift_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the below-threshold bounds and recurrence, the integer lift sequence equals p to the current index through the prescribed prefix.

**Theorem 1.8 (Exact additive lift tail).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.above_lift_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.above_lift_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the above-threshold recurrence, the lift sequence grows exactly by e times the number of subsequent indices.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.above_lift_tail`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_exponent_sum`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_layer`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.below_lift_prefix`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor_eq`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_mod`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_separation`
