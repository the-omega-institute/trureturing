# How a Rule with Close Scales Moves a Single Wall

## Abstract

For a binary rule of finite radius on the line whose scales contain close pairs, the image of a configuration with one wall is constant or has again one wall, and the images of all constants and walls fall into three cases.

A wall on the line is a picture with one colour to the left of a point and the other colour from that point on. Such a picture does not change under an enlargement with the wall at the origin. This makes it a good probe: b steps on the wall give the enlarged picture of one step.

If b and b + t are both scales and t is small, then t further steps must turn an enlargement by b into the enlargement by b + t of the same picture. In t steps nothing travels farther than r t cells, where r is the radius of the rule, and this is little compared with b. The walls of the enlarged image are at least b cells apart, so near each of them the rule sees a single wall during all these steps. This leaves very few possibilities.

**Definition 1.1 (Rules of radius r).**

$$\begin{aligned}&\forall r \in \mathbb{N}, \;F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \quad \operatorname{HasRadius}\left(r, F\right) \Leftrightarrow\\&\quad (\forall x, y: \mathbb{Z} \to \{0, 1\}, \;i \in \mathbb{Z}, \;(\forall j \in \mathbb{Z}, \;i-r \leq j \land j \leq i+r \Rightarrow x(j)=y(j))\\&\quad \quad \Rightarrow F(x)(i)=F(y)(i))\\&\quad \land (\forall p \in \mathbb{Z}, \;x: \mathbb{Z} \to \{0, 1\}, \;i \in \mathbb{Z}, \;F(j \mapsto x(j-p))(i)=F(x)(i-p))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.HasRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The new symbol of a cell depends only on the old symbols at a distance of at most r, and the rule is the same at every place.

**Definition 1.2 (Walls).**

$$\begin{aligned}&\forall c \in \{0, 1\}, \;p, i \in \mathbb{Z}, \quad (i < p \Rightarrow w_{c, p}(i)=c) \land (p \leq i \Rightarrow w_{c, p}(i)=1-c)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.wall` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number c is the symbol on the left, and p is the first cell with the other symbol.

**Theorem 1.3 (The radius of an iterate).**

$$\begin{aligned}&\forall r, t \in \mathbb{N}, \;F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \;\operatorname{HasRadius}\left(r, F\right) \Rightarrow \operatorname{HasRadius}\left(r \cdot t, F^t\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.hasRadius_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Information travels at most r cells in one step, and therefore at most r t cells in t steps.

**Theorem 1.4 (Three cases for constants and walls).**

$$\begin{aligned}&\forall r \in \mathbb{N}, \;F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \;\operatorname{HasRadius}\left(r, F\right) \land \operatorname{HasClosePairs}\left(S(F)\right) \Rightarrow\\&\quad (\exists \alpha \in \{0, 1\}, \;(\forall a \in \{0, 1\}, \;F(\overline{a})=\overline{\alpha})\\&\quad \quad \land \forall c \in \{0, 1\}, \;s \in \mathbb{Z}, \;F(w_{c, s})=\overline{\alpha})\\&\quad \lor (\exists p, q \in \mathbb{Z}, \;(\forall a \in \{0, 1\}, \;F(\overline{a})=\overline{a})\\&\quad \quad \land \forall s \in \mathbb{Z}, \;F(w_{0, s})=w_{0, s+p} \land F(w_{1, s})=w_{1, s+q})\\&\quad \lor (\exists p \in \mathbb{Z}, \;(\forall a \in \{0, 1\}, \;F(\overline{a})=\overline{1-a})\\&\quad \quad \land \forall c \in \{0, 1\}, \;s \in \mathbb{Z}, \;F(w_{c, s})=w_{1-c, s+p})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.image_const_wall` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bar denotes a constant picture, and S(F) is the set of scales of F. The rule acts on the two constants by a map of the two symbols to themselves: this map is constant, the identity, or the exchange. In the first case a run of the other colour in the image of a wall would disappear in t steps, and it is much longer than that. In the other two cases the first wall of the image is followed for t steps, which shows that its iterates have a single wall, and then the image itself has one.

In the second case the two kinds of walls may move by different amounts. For the maximum of a cell and its right neighbour, a wall with 0 on the left moves by one cell to the left, and a wall with 1 on the left stays. In the third case the amounts are equal, because all scales are odd and the two kinds of walls alternate from step to step.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.HasRadius`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.hasRadius_iterate`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.image_const_wall`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.wall`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales](CloseScales.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
