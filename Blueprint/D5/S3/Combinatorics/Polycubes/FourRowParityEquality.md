# Equality in Four-Row Parity Rounding

## Abstract

At an extreme point with a two-unit parity loss, four signed rows force two midpoint coordinates.

**Theorem 1.1 (Rigidity at an extreme point).**

$$\begin{aligned}\operatorname{FourRowParityBox}\left(I, l, u, a, c\right) \land \operatorname{Vertex}\left(x, t\right)\\\land (\forall z, \operatorname{Parity}\left(z\right) \Rightarrow \exists j, \operatorname{Score}\left(j, z\right) \le t-2)\\\Rightarrow \exists i, k, i \neq k \land (\forall q, \operatorname{OffGrid}\left(x, q\right) \Leftrightarrow (q=i \lor q=k))\\\land (\forall q, (q=i \lor q=k) \Rightarrow \exists w, \operatorname{ParityAt}\left(q, w\right) \land \operatorname{ParityAt}\left(q, w+2\right) \land \operatorname{x}\left(q\right)=w+1)\\\land (\forall j, \operatorname{Score}\left(j, x\right)=t) \land (\forall b, d, \exists j, \operatorname{SignPair}\left(j, i, k, b, d\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourRowParityEquality.four_row_parity_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be a finite set of coordinates and J the four-element set Fin 4. The integer endpoints l(i) and u(i) of each interval have matching parity. The coefficient a(j,i) is minus one or one, and c(j) is an arbitrary real offset. Score(j,v) is c(j) plus the sum of a(j,i) times v(i). Vertex(x,t) means that (x,t) is an extreme point of the set of pairs with x in the real box and t at most every row score. Parity(z) means that z lies on the integer box grid with each coordinate congruent to its lower endpoint modulo two.

OffGrid(x,q) means there is no legal parity value equal to x(q). ParityAt(q,w) means that w is a legal parity value at coordinate q. SignPair(j,i,k,b,d) means a(j,i) is minus one if b is true and one otherwise, and a(j,k) is minus one if d is true and one otherwise. When every legal vector has a row score at most t minus two, the off-grid coordinates are exactly i and k. Each equals the midpoint of adjacent legal values, every row has score t at x, and all four choices of the two Boolean signs occur.

There are at most three off-grid coordinates by the bound on interior coordinates at a vertex. On each such coordinate, take the two adjacent legal values bracketing x. Every resulting corner is blocked by a row whose loss at that corner is at least two plus its slack at x. For a row the loss drops by exactly two per coordinate changed from its worst corner. Nearest parity rounding loses at most one per off-grid coordinate, so there are at least two. In dimension three each row can block only its worst corner unless the worst loss is at least four, in which case it can also block adjacent corners. Two centers with worst losses at least four have Hamming distance at most one. Two distinct such centers are necessary to cover the cube with four rows. The two corners outside both neighborhoods must be centers of the other two rows. The resulting center set has proportional sign columns on the two coordinates transverse to the edge. Small displacements in opposite directions leave all row scores fixed and contradict extremality.

In dimension two each row can block only its worst corner, so all four sign pairs occur. Worst losses at opposite corners sum to four. Since each is at least two plus nonnegative slack, both are two and both slacks vanish. Comparing adjacent worst corners forces each midpoint equality.

For a grouped rectangular score, use the mixed membership coordinates with the unanimous endpoint contributions as row offsets, and relabel the four generators by Fin 4. When the prescribed distance is at least the number of bilateral axes, the exact grouped score bridge extends any legal mixed vector by the favorable unanimous endpoints. Its smallest generator score is bounded by the original grid optimum. An extreme optimum two units above that grid value therefore satisfies the blocking hypothesis.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourRowParityEquality.four_row_parity_equality`
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](ParityScoreRounding.md)
