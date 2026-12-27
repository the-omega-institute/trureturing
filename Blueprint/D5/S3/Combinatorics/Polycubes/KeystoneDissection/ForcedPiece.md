# A Chair Forced into a Block

## Abstract

In dimension three or more, a covered block of side two contains a chair as soon as the neighbouring blocks on one side are nearly closed.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

In the plane a large L-shaped region can be tiled by L-trominoes in ways that ignore every division into blocks. From dimension three on this freedom disappears. The reason is a local statement about one block and its neighbours. Let $\tau$ be a set of pairwise disjoint unit chairs. Call the block $2z + Q_{d}$ saturated when at most one of its cells is covered by chairs of $\tau$ that are not contained in it. A block that contains a chair of $\tau$ is saturated for $d \geq 2$, because the chair leaves only one cell free, and so is a block that meets no chair.

**Theorem 1.1 (A block behind saturated blocks contains a chair).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;3 \leq d)(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{d}))(z \in \mathbb{Z}^{d})(s \in \{ 1, - 1 \}^{d}),\\&\quad (\forall T \in \tau, \;\operatorname{IsChair}(T)) \land (\forall S, T \in \tau, \;S \neq T \Rightarrow \operatorname{Disjoint}(S, T))\\&\quad \land (\forall x \in 2z + Q_{d}, \;\exists T \in \tau, \;x \in T)\\&\quad \land (\forall z' \in \mathbb{Z}^{d}, \;z' \neq z \land (\forall i, \;z'_{i} = z_{i} \lor z'_{i} = z_{i} + s_{i}) \Rightarrow\\&\quad \quad \quad \lvert \{ x \in 2z' + Q_{d} \mid \exists T \in \tau, \;x \in T \land \neg(T \subseteq 2z' + Q_{d}) \} \rvert \leq 1)\\&\quad \quad \Rightarrow \exists T \in \tau, \;T \subseteq 2z + Q_{d}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vector $s$ chooses one of the $2^{d}$ orthant directions. The Lean statement stores the sign $s_{i}$ as a truth value, true for $1$. The $2^{d} - 1$ blocks $2z' + Q_{d}$ are the neighbours of the given block in this direction, and they are assumed to be saturated. The other neighbours may be arbitrary.

Outline of the proof. A reflection reduces the claim to $z = 0$ and $s = - \mathbf{1}$. Suppose that no chair lies in the block. A chair that covers one of its cells then sticks out of the block. If it sticks out into a neighbour of the given kind and extends over two cells of the block, it reaches several cells of saturated neighbours, although it misses only one cell of the cube around it. This contradiction shows that such chairs meet the block in one cell. Starting at the corner of the block next to the neighbours one finds two such chairs at adjacent cells, say in direction $i$. Each of the neighbours in the directions $j$ and $l$ and in the diagonal direction of $j$ and $l$ would receive a cell from both of them, unless one of the two is missing there. That makes three missing cells for two chairs, but every chair misses only one.

The argument uses three different directions $i$, $j$, $l$, and dimension two is a true exception. If the statement held for $d = 2$, working through the blocks of a bounded region from one corner would give a chair in every block, and `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks` would give as many tilings of $\operatorname{double}(F)$ as of $F$. The numbers in `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane` contradict this.

A region that is bounded on one side in every coordinate direction has blocks with nothing behind them. From there the statement propagates from block to block. This is how `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn` is proved.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
