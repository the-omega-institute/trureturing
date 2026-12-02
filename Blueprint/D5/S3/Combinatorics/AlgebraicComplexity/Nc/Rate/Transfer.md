# Descent of circuits to an algebraically closed field of the same characteristic

## Abstract

Descent of circuits to an algebraically closed field of the same characteristic

A circuit over a field F for a polynomial with integer coefficients has finitely many constants. F and an algebraically closed field KK of the same characteristic lie in a common ring T. The constants generate a finitely generated KK-algebra in T, which has a homomorphism to KK by Hilbert's Nullstellensatz (Zariski's lemma). The image of the circuit has the same number of gates and computes the same polynomial, now over KK. For approximate circuits the constants are first cut off to Laurent polynomials (Nc/Rate/Truncate.lean) and the homomorphism is applied to their coefficients.

**Theorem 1.1 (mem_range_mapRingHom_subtype).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Transfer.mem_range_mapRingHom_subtype`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Transfer.mem_range_mapRingHom_subtype` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

A Laurent polynomial over T with all coefficients in the subring A comes from a Laurent polynomial over A.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Transfer.mem_range_mapRingHom_subtype`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Truncate](Truncate.md)
