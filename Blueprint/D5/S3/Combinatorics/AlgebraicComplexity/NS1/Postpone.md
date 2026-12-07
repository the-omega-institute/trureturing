# Constants are postponed

## Abstract

Constants are postponed

`WF` applied to (program, (argument, budgets)) has, as plain weighted sum, the sum of the weights of the runs whose names of constants are exactly the given budgets. Summed over all budgets with the powers of the constants this is the value of the program.

**Theorem 1.1 (val_eq_sum_budg).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Postpone.val_eq_sum_budg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Postpone.val_eq_sum_budg` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

**Lemma 1 (postponing).** The value of a list of runs is the sum, over all budgets, of the powers of the constants times the sums of the weights of the runs that use up the budgets.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/NS1/Postpone.val_eq_sum_budg`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/NS1/EvalThm](EvalThm.md)
