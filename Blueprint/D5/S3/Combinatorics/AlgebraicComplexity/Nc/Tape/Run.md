# Runs of automata

## Abstract

Runs of automata

A letter of a run is `none` (idle) or a letter on a channel. The value of an automaton at an input is the sum, over all runs of length `t` that put the same word on both sides of every tape and the input on the input channels, of their weights.

**Definition 1.1 (runVal).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Run.runVal`

*Formalization.* `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Run.runVal` (`✓ std3`).

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The value of an automaton with transition matrices `mu`, initial state `i` and final state `e` at the input `u`: the sum over the matched runs of length `t`.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Run.runVal`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Task](Task.md)
