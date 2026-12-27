# Unit Chairs and the Keystone Dissection

## Abstract

A notched cube of double size has exactly one partition into notched cubes of the original size, and the rule that produces this partition describes the tilings of a doubled region that have a piece in every block.

Cut a cube of side two into $2^{d}$ unit cubes and remove one of them. For $d = 2$ the rest is an L-shaped tromino, for $d = 3$ it consists of seven cubes. Such a figure is called a chair. How can a chair of double size be cut into chairs of the original size?

A cell is a vector $x \in \mathbb{Z}^{d}$; it stands for the unit cube with smallest corner $x$. For a set $X$ of cells and a vector $w$ the set $w + X$ is the translate of $X$, and $\mathbf{1}$ is the vector with all entries $1$. The letters $\tau$ and $\sigma$ stand for sets of figures, that is, for sets of sets of cells, and $\operatorname{union}(\tau)$ is the union of the members of $\tau$.

**Definition 1.1 (The block of side two).**

$$\begin{aligned}&\forall(d \in \mathbb{N}), \;Q_{d} = \{ x \in \mathbb{Z}^{d} \mid \forall i, \;x_{i} = 0 \lor x_{i} = 1 \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The block has $2^{d}$ cells. Its elements also name the octants, the $2^{d}$ directions in which the corners of a cube point.

**Definition 1.2 (The chair with a given notch).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(o \in \mathbb{Z}^{d}), \;K_{o} = Q_{d} \setminus \{ o \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.notched` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For $o \in Q_{d}$ the cell $o$ is called the notch. The chair $K_{o}$ has $2^{d} - 1$ cells.

**Definition 1.3 (Unit chairs).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(T \subseteq \mathbb{Z}^{d}),\\&\quad \operatorname{IsChair}(T) \Leftrightarrow \exists w \in \mathbb{Z}^{d}, \;\exists o \in Q_{d}, \;T = w + K_{o}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.IsChair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All $2^{d}$ positions of the notch are allowed. In dimension two these are the four rotated copies of the L-tromino. In every dimension a rotation or reflection of the cubic lattice maps unit chairs to unit chairs.

**Definition 1.4 (Tilings by unit chairs).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{d}))(R \subseteq \mathbb{Z}^{d}), \;\operatorname{IsTiling}(\tau, R) \Leftrightarrow\\&\quad (\forall T \in \tau, \;\operatorname{IsChair}(T)) \land (\forall S, T \in \tau, \;S \neq T \Rightarrow \operatorname{Disjoint}(S, T))\\&\quad \land \;\operatorname{union}(\tau) = R\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.IsTiling` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A tiling of $R$ is a partition of $R$ into unit chairs. It is a set of chairs, so two tilings are equal when they have the same pieces.

**Definition 1.5 (The doubled region).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(F \subseteq \mathbb{Z}^{d}), \;\operatorname{double}(F) = \{ 2z + q \mid z \in F, \;q \in Q_{d} \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.double` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every cell $z$ of $F$ is replaced by the block $2z + Q_{d}$. This is the region $F$ enlarged by the factor two, written again as a set of unit cells.

**Definition 1.6 (The keystone rule).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{d})),\\&\quad \operatorname{dissect}(\tau) = \{ T \mid \exists w \in \mathbb{Z}^{d}, \;\exists o \in Q_{d}, \;w + K_{o} \in \tau\;\land\\&\quad \quad (T = 2w + \mathbf{1} + K_{o} \lor \exists e \in Q_{d}, \;e \neq o \land T = 2(w + e) + K_{\mathbf{1} - e}) \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rule treats each chair $w + K_{o}$ separately. The doubled chair consists of the blocks $2(w + e) + Q_{d}$ with $e \neq o$. Each block gives up the cell next to the centre of the figure and becomes a chair with notch $\mathbf{1} - e$, called an arm. The $2^{d} - 1$ cells that were given up form the central chair $2w + \mathbf{1} + K_{o}$, called the keystone. It has the notch of the original chair.

**Theorem 1.7 (The tilings obtained by the rule).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(F \subseteq \mathbb{Z}^{d}),\\&\quad \operatorname{BijOn}(\operatorname{dissect}, \{ \tau \mid \operatorname{IsTiling}(\tau, F) \},\\&\quad \quad \{ \tau \mid \operatorname{IsTiling}(\tau, \operatorname{double}(F)) \land \forall z \in F, \;\exists T \in \tau, \;T \subseteq 2z + Q_{d} \})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

$\operatorname{BijOn}(f, A, B)$ says that $f$ restricts to a bijection from $A$ onto $B$. The rule maps tilings of $F$ to tilings of $\operatorname{double}(F)$, it loses no information, and the tilings that arise are exactly those with a piece inside every block.

For $d \geq 2$ the reason is the following. A chair inside a block leaves one cell of the block free. The remaining pieces are made of these free cells, one from each block, so no piece among them contains two cells of one block. Such a piece has a smallest corner with odd entries, say $2w + \mathbf{1}$, and the blocks of its cells are those of the cells of a chair with smallest corner $w$. These chairs tile $F$, and the rule gives back the tiling.

The condition on the blocks cannot be dropped. In the plane the region $\operatorname{double}(\operatorname{double}(K_{o}))$ has $409$ tilings by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`, while $\operatorname{double}(K_{o})$ has one.

**Theorem 1.8 (The doubled chair has one tiling).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(w \in \mathbb{Z}^{d})(o \in Q_{d})(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{d})),\\&\quad (\operatorname{IsTiling}(\tau, \operatorname{double}(w + K_{o})) \Leftrightarrow \tau = \operatorname{dissect}(\{ w + K_{o} \}))\\&\quad \land \;\operatorname{dissect}(\{ w + K_{o} \}) = \{ 2w + \mathbf{1} + K_{o} \} \cup \{ 2(w + e) + K_{\mathbf{1} - e} \mid e \in Q_{d} \setminus \{ o \} \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.isTiling_double_vadd_notched_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dmitry Kamenetsky (2026). *Towards Strongly Aperiodic Monotiles in Higher Dimensions*. URL: <https://arxiv.org/abs/2610.00916>.

*Commentary.*

A chair of double size can be cut into unit chairs in one way only. The first line contains existence and uniqueness, the second line lists the $2^{d}$ pieces.

Uniqueness is seen at the outer corners. For $d \geq 2$ let $e \neq o$. The cell $2w + 3e$ is a corner of the cube of side four around the doubled chair. A unit chair has cells with both values of every coordinate, so a piece that contains this corner lies in the block $2(w + e) + Q_{d}$. Hence every block contains a piece, and the tiling comes from a tiling of $w + K_{o}$ by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks`. The only tiling of a chair is the chair itself. In dimension one a chair is a single cell and there is nothing to prove.

The dissection itself is classical. Theorem 5.1 of Kamenetsky gives explicit coordinates for all $d \geq 2$. The case $d = 3$, for the notch $\mathbf{1}$ and with a different description of the pieces, is `D5/S3/Combinatorics/Polycubes/BareChair.subdivision`.

For $d = 0$ the block is one point and the chair is empty. The empty region then has two tilings, with no piece and with the empty chair as a piece, so the hypothesis $0 < d$ is needed.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.subdivision`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.IsChair`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.IsTiling`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.block`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.double`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.isTiling_double_vadd_notched_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.notched`
