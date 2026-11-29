# Recovering a base and exponent from a carry reading

## Abstract

Can a single rational reading identify both the changed base and its exponent?

When one carry depth rises from zero to one at base p and exponent k, its one-partner ratio has numerator p times (2 p^k minus one) and denominator (p plus one) times p^k minus one. At base five and exponent three this gives 1245/749.

**Theorem 1.1 (Unique recovery from the ratio).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/FirstDepthRatio.reading_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/FirstDepthRatio.reading_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each integer base is at least two and each exponent is positive. The numerator and denominator are coprime, so equal ratios give equal numerators and denominators. These two integers fix the sum and product of p plus one and twice p^k. The smaller root identifies p and the larger identifies its power.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/FirstDepthRatio.reading_injective`
