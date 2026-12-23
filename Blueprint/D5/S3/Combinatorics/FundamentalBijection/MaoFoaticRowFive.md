# Mao's Foatic telescoping identity for inversion–rotation

## Abstract

Mao's proposed first fixed-point telescoping function for inversion–rotation works at every positive size.

The paper uses labels 1 through N. Lean uses Fin (n + 1), with N equal to n + 1 and each paper label one more than its Lean index.

**Definition 1.1 (The inversion–rotation action).**

$$\forall N \ge 1, \forall \pi \in S_{N}, \tau\left(\pi\right) = (Q^{2} \circ F^{-1} \circ I \circ F)(\pi)$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.inversionRotation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Apply the canonical Foata map, invert the resulting one-line permutation, apply the inverse Foata map, and then rotate by reversing the positions and complementing the values.

**Theorem 1.2 (Row 5 of Table 4).**

$$\forall N \ge 1, \forall \pi \in S_{N}, \left(fix_{1}\right)\left(\pi\right) - \left(fix_{N}\right)\left(\pi\right) = \left(fix_{1}\right)\left(\pi\right) - \left(fix_{1}\right)\left(\tau\left(\pi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.table4_row5` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row5` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.table4_row5` and `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row5_caption`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row5","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.table4_row5","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row5","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row5_caption","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Rotation exchanges the first and last labels in the fixed-point condition. The canonical Foata word ends in N exactly when the original permutation fixes N, and inversion of a permutation preserves its fixed points. Thus the Foatic image fixes 1 exactly when the input fixes N. The differences telescope around each orbit to give average zero.

## References

- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.inversionRotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.table4_row5`
- Dependency: [D5/S3/Combinatorics/FundamentalBijection/MaoFoatic](MaoFoatic.md)
