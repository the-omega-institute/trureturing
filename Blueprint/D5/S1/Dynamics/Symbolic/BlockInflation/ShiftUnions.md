# Unions of Shifts at Two Scales

## Abstract

The step from X to X + N commutes with block inflation at one scale b at least 2 exactly when N is empty or a product of intervals, and among the symmetric steps of radius one only three commute.

A set N of vectors gives a rule of growth on sets of lattice cells: every cell v of the set X lights all cells v + n with n in N. For N = {0, 1} on the line, every interval grows by one cell to the right. This page decides for which N the growth looks the same after an enlargement by b, when b steps of the enlarged set are compared with one step of the original set.

In the plane there are two familiar ways to grow in all directions: to the four nearest neighbours, or to all eight neighbours. Start from one cell. After b steps of the first kind on a block of side b the lit region has the shape of a diamond with cut corners, while the enlarged result of one step is a cross made of five blocks. These are different sets for every b at least 2. For the second kind both are squares of side 3 b, and the law holds. The theorems below say that this is the general picture: only steps to boxes look the same at another scale.

**Definition 1.1 (The step given by a set of shifts).**

$$\begin{aligned}&\forall V: \operatorname{AddGroup}, \;N, X \subseteq V, \quad T_N(X)=X+N=\{x+n \mid x \in X, \;n \in N\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.translateUnion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set N may be finite or infinite. If N is empty, every set is sent to the empty set.

**Definition 1.2 (Inflation of a set).**

$$\begin{aligned}&\forall V: \operatorname{Type}, \;b \in \mathbb{N}, \;X \subseteq V, \quad I_b(X)=\{v \in V \mid \lfloor v/b \rfloor \in X\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.inflateSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every cell of X is replaced by a full block of side b.

**Definition 1.3 (The scale law for sets).**

$$\begin{aligned}&\forall V: \operatorname{Type}, \;F: \operatorname{Set}\left(V\right) \to \operatorname{Set}\left(V\right), \;b \in \mathbb{N},\\&\quad \operatorname{SetScaleLaw}\left(F, b\right) \Leftrightarrow \forall X \subseteq V, \;F^b(I_b(X))=I_b(F(X))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.SetScaleLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set is a picture whose symbols are the two truth values, and this is the scale law for that alphabet.

**Theorem 1.4 (One inclusion holds for every set of shifts).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;N, X \subseteq \mathbb{Z}^\iota , \;b \in \mathbb{N}, \;1 \leq b \Rightarrow I_b(X+N) \subseteq (T_N)^b(I_b(X))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.inflate_translateUnion_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A cell of the block over x + n is reached from the corresponding cell of the block over x by b steps along the same vector n. So the prediction made on the coarse lattice is never too large. Whether the law holds is the question whether steps along different vectors reach anything else.

**Theorem 1.5 (The law at one scale holds exactly for boxes).**

$$\begin{aligned}&\forall \iota : \operatorname{Finite}, \;N \subseteq \mathbb{Z}^\iota , \;b \in \mathbb{N}, \;2 \leq b \Rightarrow\\&\quad (\operatorname{SetScaleLaw}\left(T_N, b\right) \Leftrightarrow N= \emptyset \lor \exists J: \iota \to \operatorname{Set}\left(\mathbb{Z}\right),\\&\quad \quad (\forall i \in \iota , \;J_i \neq \emptyset \land \forall a, c \in J_i, \;t \in \mathbb{Z}, \;a \leq t \land t \leq c \Rightarrow t \in J_i)\\&\quad \quad \land N= \prod _{i \in \iota}J_i)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.scaleLaw_translateUnion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sets J in the statement are the nonempty intervals of integers. They may be bounded, half-lines, or all of the integers. The condition on N does not mention b, so a step that satisfies the law at a single scale at least 2 satisfies it at every scale.

That boxes work is a computation in each coordinate: b steps along an interval cover the interval with b times the ends.

For the converse, let n and m be two points of N. Make b - 1 steps along n and one step along m, starting from a suitable cell of a block. The law says that the block in which the walk ends belongs to a point of N. In this way N contains the points that lie one b-th of the way from n to m, rounded up or down in every coordinate independently. If n and m differ by at most 1 in every coordinate, these points fill the whole box between n and m. If not, one of them, say q, lies strictly between n and m. By induction on the distance N contains the box between n and q and the box between q and m. Let p be any point of the box between n and m. Replace those coordinates of p that do not lie between n and q by the coordinates of q. This gives a point of the first box, and in the same way p gives a point of the second box. The point p lies in the box between these two points, their distance is again smaller, and a third use of the induction shows that p is in N. So N contains, with any two points, the box between them, and a set with this property is a product of intervals.

The distance in this induction is the sum of the distances of all coordinates, so the number of coordinates has to be finite. For infinitely many coordinates the statement is false: the set of all vectors with finitely many nonzero entries satisfies the law at every b at least 1 and is not a product of intervals.

**Definition 1.6 (Signed permutations of the axes).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;\pi \in \operatorname{Perm}\left(\iota\right), \;\varepsilon : \iota \to \{-1, 1\}, \;v \in \mathbb{Z}^\iota , \;i \in \iota ,\\&\quad P_{\pi , \varepsilon}(v)_i=\varepsilon _i \cdot v_{\pi (i)}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.signedPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These maps permute the coordinates and change some signs. In the plane they are the eight symmetries of the square around the origin.

**Theorem 1.7 (Symmetric steps of radius one).**

$$\begin{aligned}&\forall \iota : \operatorname{Finite}, \;F: \operatorname{Set}\left(\mathbb{Z}^\iota\right) \to \operatorname{Set}\left(\mathbb{Z}^\iota\right),\\&\quad (\forall p \in \mathbb{Z}^\iota , \;X \subseteq \mathbb{Z}^\iota , \;F(X+p)=F(X)+p)\\&\quad \land (\forall C \subseteq \operatorname{Set}\left(\mathbb{Z}^\iota\right), \;F(\cup _{X \in C}X)= \cup _{X \in C}F(X))\\&\quad \land (\forall \pi \in \operatorname{Perm}\left(\iota\right), \;\varepsilon : \iota \to \{-1, 1\}, \;X \subseteq \mathbb{Z}^\iota ,\\&\quad \quad F(P_{\pi , \varepsilon}(X))=P_{\pi , \varepsilon}(F(X)))\\&\quad \land F(\{0\}) \subseteq \{-1, 0, 1\}^\iota \Rightarrow\\&\quad \quad \forall b \in \mathbb{N}, \;2 \leq b \Rightarrow (\operatorname{SetScaleLaw}\left(F, b\right) \Leftrightarrow (\forall X \subseteq \mathbb{Z}^\iota , \;F(X)= \emptyset)\\&\quad \quad \quad \lor (\forall X \subseteq \mathbb{Z}^\iota , \;F(X)=X) \lor (\forall X \subseteq \mathbb{Z}^\iota , \;F(X)=X+\{-1, 0, 1\}^\iota))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.scaleLaw_symmetric_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unions range over all families of sets, including the empty family, so F sends the empty set to itself. A step that commutes with shifts and with unions is determined by the image N of one cell, and it is the step from X to X + N. The symmetries of the axes act on N. If N is a box, its sides are equal intervals that are symmetric about 0, and inside the cube of side 3 only the single point and the whole cube remain.

In dimension at least 2, the step to the nearest neighbours in the directions of the axes, with or without the cell itself, is symmetric and is none of the three. So it fails the law at every b at least 2.

Here too the number of coordinates has to be finite. With infinitely many coordinates, the vectors with entries -1, 0 and 1 of which finitely many are nonzero give a fourth step that satisfies all conditions and the law.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.SetScaleLaw`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.inflateSet`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.inflate_translateUnion_subset`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.scaleLaw_symmetric_iff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.scaleLaw_translateUnion_iff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.signedPerm`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.translateUnion`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
