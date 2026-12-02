# The cut: definitions

## Abstract

The cut: definitions

An automaton (`mu`, `i`, `e`) with tapes `S` and one input, `K` blocks of `T` steps. Parties: the blocks (`Fin.castAdd K κ`) and `K` input parties (`Fin.natAdd K κ`), which hold the parts of the input, `ℓ` letters each. The input is treated as one more tape (`none`), written by the input parties and read by the blocks. All segments written by party `a` and read by party `b` are put into one string, which is cut into units.

**Definition 1.1 (sideString).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Defs.sideString`

*Formalization.* `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Defs.sideString` (`✓ std3`).

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The string on a side: for every block the label and the string of the law.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Defs.sideString`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Blocks](Blocks.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Play](Play.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Units](Units.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/LowDegree](../LowDegree.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Refine](../Tape/Refine.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Run](../Tape/Run.md)
