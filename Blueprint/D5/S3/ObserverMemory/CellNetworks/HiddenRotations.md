# Turning the axes without moving the cells

## Abstract

In a connected network of cells with three axes the axes can be turned while all cells stay in place exactly if every closed walk passes an even number of transpositions; then there are exactly three such symmetries, the identity included.

The axes of a cell are numbered by $k \in \mathbb{Z}/d$. For $d \geq 1$ there are $d$ axes, and for $d=0$ there is one for every integer. The cell carries two public words $p$ and $n$, the previous one and the present one, with one bit on every axis, and a private word $u$ with one digit from $\{0, 1, 2, 3\}$ on every axis. Bits are added modulo two, and digits are added bit by bit in binary, that is, by exclusive or. On this page there are three axes.

In a network the cells are the vertices of a graph. A cell reads the present public words of its neighbours, each through a permutation of the axes that belongs to the pair of cells, and adds them up. This sum is its field. The set of networks with the cells $V$ is written $\operatorname{Net}_{3}(V)$; a network $N=(G, s)$ consists of a graph $G$ on $V$ and of the couplings $s_{ij}$ for neighbours $i \sim j$. A relabelling $g=(\pi, \tau)$ in $\operatorname{Rel}_{3}(V)$ permutes the cells by $\pi$ and, at every cell $i$, the axes by $\tau_{i}$. It is a symmetry of $N$ if it commutes with the dynamics, and $\operatorname{Sym}(N)$ is the group of the symmetries. The rotation $\rho_{a}$ sends the axis $k$ to $k+a$.

A symmetry that leaves every cell in its place can only turn the axes of every cell cyclically, say the axes of the cell $i$ by $a_{i} \in \mathbb{Z}/3$. Such a symmetry cannot be seen in the arrangement of the cells, so it is called hidden. The condition of `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff` relates the turns of neighbours. A coupling that is a cyclic rotation commutes with rotations, so both cells turn alike. A coupling that exchanges two axes inverts rotations, so the two cells turn in opposite directions.

Going around a closed walk, the direction changes once for every transposition. This gives a condition on closed walks. It is the condition of balance for signed graphs, which goes back to Harary; see `D5/L/harary1953notion`.

**Definition 1.1 (Balanced networks).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{3}(V)),\;\operatorname{Balanced}(N) \Leftrightarrow\\&\quad \forall (i : V)(w : \operatorname{Walk}_{G}(i, i)),\;2 \mid \operatorname{card}\{(j, k) \in w \mid \operatorname{sgn}(s_{jk})=-1\}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.Balanced` (`✓ std3`).

*Citation.* Thomas Zaslavsky (2012). *Six signed Petersen graphs, and their automorphisms*. DOI: [10.1016/j.disc.2011.12.010](https://doi.org/10.1016/j.disc.2011.12.010). URL: <https://arxiv.org/abs/1303.3347v1>.

*Commentary.*

The set is counted with multiplicity: a pair of neighbours counts every time the walk steps from $j$ to $k$. The sign of a permutation of three axes is $-1$ exactly for the three transpositions.

**Definition 1.2 (Hidden symmetries).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(N : \operatorname{Net}_{3}(V)),\;\operatorname{Hid}(N)=\{(\pi, \tau) \in \operatorname{Sym}(N) \mid \pi=1\}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.hiddenSymmetries` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the symmetries that move no cell. They form a subgroup.

**Definition 1.3 (Staggered rotations).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(\theta : V \to \{1, -1\})(a : \mathbb{Z}/3),\;\operatorname{st}_{\theta}(a)=(1, i \mapsto \rho_{\theta_{i}a})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.staggered` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

No cell moves. The axes turn by $a$ at the cells of sign $1$ and by $-a$ at the cells of sign $-1$.

**Theorem 1.4 (Balance is a choice of signs).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{3}(V)),\;\operatorname{Balanced}(N) \Leftrightarrow\\&\quad \exists (\theta : V \to \{1, -1\}),\;\forall (i, j : V),\;i \sim j \Rightarrow \theta_{i}\theta_{j}=\operatorname{sgn}(s_{ij})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.balanced_iff` (`✓ std3`). ∎

*Citation.* Thomas Zaslavsky (2012). *Six signed Petersen graphs, and their automorphisms*. DOI: [10.1016/j.disc.2011.12.010](https://doi.org/10.1016/j.disc.2011.12.010). URL: <https://arxiv.org/abs/1303.3347v1>.

*Commentary.*

A network is balanced exactly if its cells can be given signs such that neighbours have equal signs across a rotation and opposite signs across a transposition.

This is the balance theorem of Harary, cited in `D5/L/harary1953notion`, in the form with signs of the vertices. It is also the case of the group $\{1, -1\}$ in `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_closed_zigzag_holonomy_eq_one`, which concerns elements of any group on the arrows of any directed graph, and it is derived from there. The step in between is short. In a balanced network the signs of $s_{ij}$ and $s_{ji}$ agree, since the walk from $i$ to $j$ and back is closed. So a path that uses some arrows backwards has the same sign as a walk in the network.

If signs $\theta$ exist, then the signs of the couplings along a closed walk multiply to one. For the converse one chooses a cell in every connected component and gives every cell the product of the signs along a walk from there. Balance makes this independent of the walk.

**Theorem 1.5 (When the axes can be turned in place).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{3}(V)),\;\operatorname{Connected}(G) \Rightarrow\\&\quad ((\exists g=(\pi, \tau) \in \operatorname{Sym}(N),\;\pi=1 \land g \neq 1) \Leftrightarrow \operatorname{Balanced}(N))\\&\quad \land \forall (\theta : V \to \{1, -1\}),\;(\forall (i, j : V),\;i \sim j \Rightarrow \theta_{i}\theta_{j}=\operatorname{sgn}(s_{ij})) \Rightarrow\\&\quad \quad \exists (e : \mathbb{Z}/3 \to \operatorname{Hid}(N)),\;\operatorname{GroupIsomorphism}(e) \land \forall (a : \mathbb{Z}/3),\;e(a)=\operatorname{st}_{\theta}(a)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A connected network has a hidden symmetry other than the identity exactly if every closed walk passes an even number of transpositions. In that case the hidden symmetries form a cyclic group of order three, and they are the staggered rotations for the signs of the previous theorem.

The rotation at one cell determines the rotations at its neighbours, and by connectedness at all cells. This leaves at most three hidden symmetries. If one cell turns by $a \neq 0$, then every cell turns by $a$ or by $-a$, and these two values are different. Comparing them with $a$ gives the signs $\theta$.

Three cells in a triangle, coupled by transpositions, have no hidden symmetry, because the walk around the triangle passes three of them. On a square of four cells, coupled by transpositions, the axes can be turned.

**Theorem 1.6 (When one rotation serves all cells).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{3}(V))(b : \mathbb{Z}/3),\;b \neq 0 \Rightarrow\\&\quad ((1, i \mapsto \rho_{b}) \in \operatorname{Sym}(N) \Leftrightarrow \forall (i, j : V),\;i \sim j \Rightarrow \operatorname{sgn}(s_{ij})=1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.uniform_rotation_mem_symmetries_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The axes of all cells can be turned by the same $b \neq 0$ exactly if there is no transposition between neighbours. The network need not be connected.

Across a transposition neighbours have to turn by $a$ and by $-a$, and $a \neq -a$ in $\mathbb{Z}/3$ unless $a=0$. So two cells that read each other through the same transposition have hidden symmetries, but no uniform one. Every closed walk between them passes the transposition an even number of times.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_closed_zigzag_holonomy_eq_one`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.Balanced`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.balanced_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.hiddenSymmetries`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.staggered`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.uniform_rotation_mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff`
- Dependency: [D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion](../../ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.md)
- Dependency: [D5/S3/ObserverMemory/CellNetworks/Symmetries](Symmetries.md)
