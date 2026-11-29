# An observation with arbitrarily many compatible changes

## Abstract

How many depth changes at base three can give the same one-partner count ratio?

A primary component has exponent k and initial depth t. Write n = k − t for the positive distance to the exponent. Comparing the one-partner counts before and after a unit increase gives a rational reading.

**Theorem 1.1 (One value at many distinct positive distances).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/SinglePartnerMultiplicity.arbitrarily_many_distances`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/SinglePartnerMultiplicity.arbitrarily_many_distances` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each requested count m, the distances 1, 3, …, 2m − 1 admit nonnegative starting depths with one shared reading. The proof chooses the common rational value explicitly. Powers of three modulo four make all constructed starting depths integers. The Lean statement uses the arithmetic ratio derived from the primary carry law.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/SinglePartnerMultiplicity.arbitrarily_many_distances`
