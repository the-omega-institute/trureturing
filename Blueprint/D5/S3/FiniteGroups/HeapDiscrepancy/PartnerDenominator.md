# Recovering an exponent bound after cancellation

## Abstract

What does the denominator of an adjacent return ratio tell us?

Raise the initial carry depth t by one at a primary factor. Write p for the base and n for the positive distance to the exponent. The rational excess is the ratio of the one-partner counts minus one. The arithmetic statements apply to every integer base at least two.

**Theorem 1.1 (The factor that cancels).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator.den_formula`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator.den_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put a = pⁿ − 1 and b = p + (p − 1)t. The raw numerator is (p − 1)a and the raw denominator is b + (b + 1)a. The latter is coprime to p − 1, and reducing it modulo a leaves b. The canceled factor is gcd(a,b).

**Theorem 1.2 (A measured denominator bounds the distance).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator.base_power_lt_den`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator.base_power_lt_den` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canceled factor is at most b. At positive distance, the raw denominator is strictly larger than b times pⁿ. Consequently the reduced denominator still exceeds pⁿ, regardless of the starting depth. For p = 5, n = 3 and t = 0 the excess is 496/749 and 125 is below 749.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator.base_power_lt_den`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator.den_formula`
