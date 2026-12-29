# Exact finite golden tame tower growth arithmetic

## Abstract

GoldenTameTower

**Theorem 1.1 (Exact weighted finite refinement).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.weighted_refinement`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.weighted_refinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the prior signed residue weights by a coefficient constant on the refined cell preserves the exact sum law.

**Theorem 1.2 (Strict principal threshold recurrence).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive rational input and multiplier greater than one, the min recurrence lower bound forces strict growth.

**Theorem 1.3 (Below-threshold recurrence).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_low`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_low` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the linear threshold inequality holds, the min recurrence lower bound is the multiplicative lower bound.

**Theorem 1.4 (Positive recurrence at every index).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive initial input stays positive under the stated min recurrence.

**Theorem 1.5 (Multiplicative lower bound below threshold).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.below_threshold_product`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.below_threshold_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a sequence still lies below the threshold at index j, its value is at least the initial value multiplied by p to the power j.

**Theorem 1.6 (Explicit rank crossing bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.rank_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.rank_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive initial value with the stated rank lower bound must cross the threshold by any index R satisfying the strict rank inequality.

**Theorem 1.7 (Exact additive growth past threshold).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.linear_after_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.linear_after_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A recurrence with unit increments above the threshold grows by exactly k after k further indices.

**Theorem 1.8 (Finite total additive growth).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.total_linear_growth`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTameTower.total_linear_growth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the prescribed additive increments over a finite index type gives exactly its cardinality times the increment.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.below_threshold_product`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.linear_after_threshold`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.rank_crossing`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_low`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_positive`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_strict`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.total_linear_growth`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTameTower.weighted_refinement`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment](GoldenAnalyticMoment.md)
