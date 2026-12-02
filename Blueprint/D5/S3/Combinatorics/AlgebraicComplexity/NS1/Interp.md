# An interpreter that counts the names of constants

## Abstract

An interpreter that counts the names of constants

**Theorem 1.1 (AZ_ev).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Interp.AZ_ev`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Interp.AZ_ev` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

`IF` is a formula of the language that evaluates formulas; instead of multiplying by a named constant it subtracts 1 from a budget. `WF` also checks that in the end the budgets are used up. These formulas are plain: they use no named constants.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Interp.AZ_ev`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/NS1/Budget](Budget.md)
