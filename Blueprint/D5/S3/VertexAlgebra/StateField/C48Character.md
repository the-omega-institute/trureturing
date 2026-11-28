# The Central-Charge-48 Character

## Abstract

The central-charge-48 character and its grade dimensions

**Theorem 1.1 (Weight-24 form and dimensions in grades three through five).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48Character.character_formula_and_dimensions`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48Character.character_formula_and_dimensions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d be a sequence of natural numbers beginning with 1, 0, 1. If Δ² times the Laurent series Z = Σ d(n) q^(n−2) is the period-one expansion of a level-one weight-24 form, that form is E₄⁶ − 1488 E₄³Δ + 159769 Δ². Witten gives the equivalent formula Z = J² − 393767, where J = E₄³/Δ − 744 (arXiv:0706.3359).

The integer coefficient certificate gives agreement through degree two. The level-one Sturm bound forces equality of the forms. Comparing the next three coefficients gives dimensions 42,987,520, 40,491,909,396 and 8,504,046,600,192.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48Character.character_formula_and_dimensions`
- Dependency: [D5/S3/Arith/ModularForms/IntegralDiscriminant](../../Arith/ModularForms/IntegralDiscriminant.md)
