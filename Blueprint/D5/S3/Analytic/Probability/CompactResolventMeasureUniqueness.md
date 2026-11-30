# Local resolvent integrals determine finite measures

## Abstract

Local resolvent integrals determine finite measures.

**Theorem 1.1 (Uniqueness from local resolvent tests).**

Lean statement: `D5/S3/Analytic/Probability/CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two finite Borel measures on [0,1] and any ε>0, suppose their integrals of x↦(1+t x)⁻¹ agree for every 0<t<ε. Then the measures are equal. The finite geometric remainder bounds each error by t times the measure mass. Squeezing at t=0 recovers all monomial moments. Polynomial density and uniqueness then give equality.

## References

- Truth anchor: `D5/S3/Analytic/Probability/CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals`
