# Sum machines

## Abstract

Sum machines

**Theorem 1.1 (run_det).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Machine.run_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Machine.run_det` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Data are binary trees. A program is a formula of a small functional language; it is applied to a tree. A formula may guess a bit, reject, multiply the weight of the run by a fixed constant `θ` of the ring `A` (named by a list of bits), or by a constant that is *only named* (`mul`); the names are kept in the *bill* of the run. `run a b` applies the program that is the value of `a` to the value of `b`. Every step costs 1. `Ev θ F x l`: all runs of the formula `F` at the tree `x` stop, and `l` is the list of the accepting runs.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Machine.run_det`
