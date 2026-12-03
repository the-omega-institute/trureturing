# Truncation of the constants of an approximate circuit

## Abstract

Truncation of the constants of an approximate circuit

An approximate circuit has constants in the field of Laurent series in ε. If every constant is cut off at a high power of ε, the output changes only by terms with positive powers of ε. So the constants may be taken to be Laurent polynomials. This is the first half of the proof of the lemma of the paper that reduces to the algebraic closure of the prime field; the second half is in Nc/Rate/Transfer.lean.

**Theorem 1.1 (of_laurentPolynomial).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Truncate.of_laurentPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Truncate.of_laurentPolynomial` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Conversely, a circuit over the Laurent polynomials in ε is a circuit over the Laurent series.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Truncate.of_laurentPolynomial`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Final/CClasses](../Final/CClasses.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Defs](Defs.md)
