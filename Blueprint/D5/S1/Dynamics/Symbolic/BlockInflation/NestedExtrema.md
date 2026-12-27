# Nested Maxima and Minima at Two Scales

## Abstract

A nested rule of maxima and minima over intervals along distinct axes satisfies the scale law at one b at least 2 exactly when every window outside the first block of equal quantifiers has two points.

Two players look at a picture with numbers in the cells. The first player wants to end at a large number, the second at a small one. The first moves along the first axis by an amount of free choice from an interval, then the second moves along the second axis by an amount from another interval, and so on. The value of this game, as a function of the starting cell, is a rule on pictures: a maximum over one axis of a minimum over the next axis, and so on.

After an enlargement by b the same game is played for b rounds with small moves. The question is whether the value stays the same. The players now see part of the other moves before they finish their own, and this can help them. The theorem says exactly when it does not: the windows after the first change of players must have two points.

**Definition 1.1 (One quantifier).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \quad \operatorname{Quantifier}\left(\iota\right)=\{(k, m, s, t) \mid k \in \iota , \;m \in \{\operatorname{max}, \operatorname{min}\}, \;s, t \in \mathbb{Z}, \;s \leq t\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.Quantifier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A quantifier names an axis k, a maximum or a minimum, and a window, the nonempty interval of the integers from s to t.

**Definition 1.2 (The rule of one quantifier).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;A: \operatorname{Lattice}, \;k \in \iota , \;s, t \in \mathbb{Z}, \;s \leq t \Rightarrow \forall x: \mathbb{Z}^\iota \to A, \;v \in \mathbb{Z}^\iota ,\\&\quad \operatorname{step}\left((k, \operatorname{max}, s, t), x\right)(v)= \max _{s \leq i \leq t}x(v+i \cdot e_k)\\&\quad \land \operatorname{step}\left((k, \operatorname{min}, s, t), x\right)(v)= \min _{s \leq i \leq t}x(v+i \cdot e_k)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.quantifierStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector e_k is the unit vector of the axis k. In a general lattice of symbols the maximum is the join and the minimum is the meet.

**Definition 1.3 (Nested rules).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;A: \operatorname{Lattice}, \;q \in \operatorname{Quantifier}\left(\iota\right), \;Q \in \operatorname{List}\left(\operatorname{Quantifier}\left(\iota\right)\right), \;x: \mathbb{Z}^\iota \to A,\\&\quad \operatorname{nestedRule}\left([\;], x\right)=x \land \operatorname{nestedRule}\left([q, Q], x\right)=\operatorname{step}\left(q, \operatorname{nestedRule}\left(Q, x\right)\right)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.nestedRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first quantifier of the list is the outermost one and corresponds to the first move of a round. The brackets around q and Q denote the list with the first member q, followed by the members of Q. The empty list gives the identity.

**Definition 1.4 (Outside the first block).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;Q \in \operatorname{List}\left(\operatorname{Quantifier}\left(\iota\right)\right), \quad \operatorname{outsideFirstBlock}\left(Q\right)=[L_i \mid \exists j \leq i, \;\operatorname{type}\left(L_j\right) \neq \operatorname{type}\left(L_0\right)]\\&\quad \operatorname{where} \quad L=[(k, m, s, t) \in Q \mid s < t], \quad \operatorname{type}\left((k, m, s, t)\right)=m\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.outsideFirstBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The members of the list L are written L_0, L_1 and so on, and the square brackets keep the order of the list.

In words: delete from a list of quantifiers those whose window is a single point, since they only shift the picture. In the remaining list the first block is the longest initial run of equal quantifiers: all maxima or all minima. The function returns the quantifiers after this run. For the list max, max, min, max with windows of more than one point it returns the last two quantifiers.

**Theorem 1.5 (The criterion for nested rules).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;A: \operatorname{Lattice}, \;(\exists a, c \in A, \;a \neq c) \Rightarrow\\&\quad \forall Q \in \operatorname{List}\left(\operatorname{Quantifier}\left(\iota\right)\right), \;\operatorname{Distinct}\left(\operatorname{axes}\left(Q\right)\right) \Rightarrow \forall b \in \mathbb{N}, \;2 \leq b \Rightarrow\\&\quad \quad (\operatorname{ScaleLaw}\left(\operatorname{nestedRule}\left(Q\right), b\right) \Leftrightarrow \forall (k, m, s, t) \in \operatorname{outsideFirstBlock}\left(Q\right), \;t=s+1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.scaleLaw_nestedRule_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The axes of the quantifiers in the list have to be different from each other. The list may use only some of the axes, and the alphabet is any lattice with at least two elements, for instance the two colours 0 and 1 with their order. The condition does not mention b, so the law at one scale at least 2 gives the law at all scales.

If only maxima occur, the rule is a maximum over a box and the condition is empty. The first rules that mix the two are the maxima over s from 0 to h of the minima over t in {0, 1}: they satisfy the law at every scale, for every h.

For sufficiency, the players of the first block repeat the same move in every round. The owner of a later axis has a window of two points. This player makes small steps until the position on the axis is the last cell of the first block, and waits there. In the last round both blocks can still be reached, and the final blocks of all earlier axes are known, as in the original game. So each player can secure the value of the original game.

For necessity, let a minimum over at least three points come after a maximum over at least two. There is a picture on these two axes in which the first player loses the original game. In the game with b rounds this player starts in the last cell of a block and waits until the last round. By then it is visible whether the opponent has left the first block, and the first player goes to the row in which the opponent can no longer reach a zero.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.Quantifier`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.nestedRule`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.outsideFirstBlock`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.quantifierStep`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.scaleLaw_nestedRule_iff`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
