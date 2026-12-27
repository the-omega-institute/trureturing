# Exact Rules Beyond OR and AND

## Abstract

In every dimension at least two there are infinitely many binary rules that satisfy the scale law at every scale and are neither an OR nor an AND over a finite set of shifts.

An OR over a box of shifts and an AND over a box satisfy the scale law at every scale. Shifts are the special case of one point. On the line these and the constant rules are the only binary cellular automata with all scales. In the plane there are more, and there are infinitely many of them.

**Definition 1.1 (The rules).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;i, j \in \iota , \;h \in \mathbb{N}, \;x: \mathbb{Z}^\iota \to \{0, 1\}, \;v \in \mathbb{Z}^\iota ,\\&\quad M_{i, j, h}(x)(v)= \max _{0 \leq s \leq h} \min _{0 \leq t \leq 1}x(v+s \cdot e_i+t \cdot e_j)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules.maxMinRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the plane, with i horizontal and j vertical, the new value of a cell is 1 when one of the h + 1 vertical dominoes that start in the row of the cell, at the horizontal distances 0, 1, up to h, is filled with ones.

**Theorem 1.2 (Infinitely many exact rules).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;i, j \in \iota , \;i \neq j \Rightarrow (\forall h, k \in \mathbb{N}, \;M_{i, j, h}=M_{i, j, k} \Rightarrow h=k)\\&\quad \land \forall h \in \mathbb{N}, \;1 \leq h \Rightarrow (\forall b \in \mathbb{N}, \;1 \leq b \Rightarrow \operatorname{ScaleLaw}\left(M_{i, j, h}, b\right))\\&\quad \quad \land \forall N \subseteq \mathbb{Z}^\iota , \;\operatorname{Finite}\left(N\right) \Rightarrow\\&\quad \quad \quad (\exists x: \mathbb{Z}^\iota \to \{0, 1\}, \;v \in \mathbb{Z}^\iota , \;M_{i, j, h}(x)(v) \neq \max _{n \in N}x(v+n))\\&\quad \quad \quad \land (\exists x: \mathbb{Z}^\iota \to \{0, 1\}, \;v \in \mathbb{Z}^\iota , \;M_{i, j, h}(x)(v) \neq \min _{n \in N}x(v+n))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules.maxMinRule_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maximum over an empty set is 0 and the minimum over an empty set is 1, so the constant rules are excluded as well.

The law follows from the criterion for nested rules: the only quantifier after the first one has a window of two points. The rule is not an OR, because a single 1 never produces a 1, while an OR over a nonempty set turns some single 1 into a 1, and the OR over the empty set is constantly 0. It is not an AND, because each of the first two dominoes alone produces a 1. They have no cell in common, so the AND would be over the empty set, and it would be constantly 1. Two rules with different h are distinguished by one filled domino at the larger distance.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules.maxMinRule`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules.maxMinRule_exact`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema](NestedExtrema.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
