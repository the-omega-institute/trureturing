# All Exact Rules with a Two by Two Window

## Abstract

Of the 65536 binary rules on the plane whose window is a square of four cells, exactly 24 satisfy the scale law at 2 and at 3, and these satisfy it at every scale.

The new colour of a cell of the plane is computed from four cells: the cell itself, its right neighbour, its upper neighbour, and the cell diagonally above to the right. They are called a, b, c, d in this order. A rule of this kind is a Boolean function of four variables, so there are 65536 rules. This page lists those that look the same after an enlargement.

**Definition 1.1 (Tables).**

$$\begin{aligned}&\operatorname{SquareTable}=\{0, 1\} \to \{0, 1\} \to \{0, 1\} \to \{0, 1\} \to \{0, 1\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.SquareTable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A table takes the four symbols a, b, c, d one after the other and returns the new symbol.

**Definition 1.2 (The rule of a table).**

$$\begin{aligned}&\forall g \in \operatorname{SquareTable}, \;x: \mathbb{Z}^2 \to \{0, 1\}, \;u, v \in \mathbb{Z},\\&\quad R_g(x)(u, v)=g(x(u, v), x(u+1, v), x(u, v+1), x(u+1, v+1))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.squareRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Different tables give different rules, because every combination of four symbols occurs in some picture.

**Definition 1.3 (The 24 tables).**

$$\begin{aligned}&\operatorname{exactTables}=\{0, \;1, \;a, \;b, \;c, \;d,\\&\quad a \lor b, \;a \land b, \;c \lor d, \;c \land d, \;a \lor c, \;a \land c, \;b \lor d, \;b \land d,\\&\quad a \lor b \lor c \lor d, \;a \land b \land c \land d,\\&\quad a c \lor b d, \;a c \lor b d \lor b c, \;a c \lor b d \lor a d, \;a c \lor b d \lor b c \lor a d,\\&\quad a b \lor c d, \;a b \lor c d \lor b c, \;a b \lor c d \lor a d, \;a b \lor c d \lor b c \lor a d\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.exactTables` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A product such as a c stands for the AND of a and c. The list contains the two constants, the four shifts, the OR and the AND over the two rows, the two columns and the whole square, and eight mixed rules. Among the mixed rules, a c or b d is the maximum over the two columns of the minimum in a column. If b c and a d are added to it, the result is the minimum over the two rows of the maximum in a row.

**Theorem 1.4 (Three equivalent conditions).**

$$\begin{aligned}&\forall g \in \operatorname{SquareTable},\\&\quad (\operatorname{ScaleLaw}\left(R_g, 2\right) \land \operatorname{ScaleLaw}\left(R_g, 3\right) \Leftrightarrow \forall b \in \mathbb{N}, \;1 \leq b \Rightarrow \operatorname{ScaleLaw}\left(R_g, b\right))\\&\quad \land (\operatorname{ScaleLaw}\left(R_g, 2\right) \land \operatorname{ScaleLaw}\left(R_g, 3\right) \Leftrightarrow g \in \operatorname{exactTables})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.squareRule_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Twenty of the tables are nested maxima and minima, and the criterion for nested rules gives the law at every scale. The other four, for instance a c or b d or b c, lie between two nested rules that satisfy the law. The two nested rules differ only on the squares in which exactly two diagonal cells are 1. For these two patterns the evolution of the enlarged picture is written down explicitly: in b steps the corner of the four blocks moves through the block below, and at the end the block has the right colour.

That no other table occurs is a finite question. When the window has two cells in each direction, the value of the b-th iterate in a block of side b depends on four blocks only. So the law at 2 and 3 is a finite system of conditions on the 16 entries of the table. A search that fixes the entries one at a time and discards a partial table as soon as a condition fails ends with the 24 tables. The search is evaluated inside the proof checker.

**Theorem 1.5 (There are 24 rules).**

$$\begin{aligned}&\lvert \{F: (\mathbb{Z}^2 \to \{0, 1\}) \to (\mathbb{Z}^2 \to \{0, 1\}) \mid\\&\quad \exists g \in \operatorname{SquareTable}, \;F=R_g \land \operatorname{ScaleLaw}\left(F, 2\right) \land \operatorname{ScaleLaw}\left(F, 3\right)\} \rvert =24\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.ncard_squareRule_scaleLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The count is a count of rules as maps on pictures. The 24 tables in the list are pairwise different, and different tables give different rules.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.SquareTable`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.exactTables`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.ncard_squareRule_scaleLaw`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.squareRule`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.squareRule_tfae`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema](NestedExtrema.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
