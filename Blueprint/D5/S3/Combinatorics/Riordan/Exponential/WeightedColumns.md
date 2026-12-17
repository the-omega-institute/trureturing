# Weighted Riordan columns

## Abstract

Weighted coefficient columns realize the formal substitution product by finite matrix multiplication.

**Definition 1.1 (Weighted entries).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.entry`

*Formalization.* `D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.entry` (`✓ std3`).

*Citation.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Commentary.*

Multiply the coefficient in degree n of A times F to the kth power by w(n)/w(k). The exponential residue group uses w(n) = (ℓn+r)!. The Lean definition takes a weight sequence over an arbitrary field.

**Theorem 1.2 (Product of weighted columns).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.entry_mul_range`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.entry_mul_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Commentary.*

For nonzero weights and F with zero constant coefficient, the product column has multiplier A times B composed with F and substitution G composed with F. Truncating at the row index gives the finite sum of entry products. The two initial columns recover both symbols when the multiplier is a unit.

## References

- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.entry`
- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/WeightedColumns.entry_mul_range`
