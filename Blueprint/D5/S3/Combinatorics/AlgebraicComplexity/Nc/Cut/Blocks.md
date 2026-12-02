# Blocks of a run

## Abstract

Blocks of a run

A run of `K * T` steps is cut into `K` blocks of `T` steps. The value of the automaton is a sum, over the states between the blocks, over the ways to cut the inputs, and over the common segments `X s α β` written on tape `s` by block `α` and read by block `β` (staircase support), of the product of the weights of the blocks.

**Theorem 1.1 (runVal_blocks).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Blocks.runVal_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Blocks.runVal_blocks` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The value as a sum over states and over what the blocks emit.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Blocks.runVal_blocks`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Refine](../Tape/Refine.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Run](../Tape/Run.md)
