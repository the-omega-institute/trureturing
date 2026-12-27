# Dissections into Congruent Chairs of a Given Scale

## Abstract

In every positive dimension other than two, a chair enlarged by a power of two has exactly one dissection into congruent chairs of a smaller scale, and no box of dimension three or more can be dissected into congruent chairs.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

The closed region of a set $X$ of cells is $\operatorname{solid}(X)$, the union of the closed unit cubes of its cells. An isometry $\varphi \in \operatorname{Isom}(\mathbb{R}^{d})$ is a rotation or reflection followed by a translation. $\operatorname{IsDissection}(D, R)$ says that the members of $D$ have pairwise disjoint interiors and that their union, written $\operatorname{union}(D)$, is $R$, and $\operatorname{IsChairDissection}(D, R)$ says in addition that they are congruent to the closed unit chair $\operatorname{solid}(K_{\mathbf{1}})$. These notions are defined in `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs`.

**Theorem 1.1 (One scale).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(j, k \in \mathbb{N}, \;j \leq k, \;d \neq 2 \lor k \leq j + 1)(o \in Q_{d})(D \subseteq \operatorname{Set}(\mathbb{R}^{d})),\\&\quad (\operatorname{IsDissection}(D, \operatorname{solid}(\operatorname{double}^{k}(K_{o}))) \land \forall T \in D, \;\exists \varphi \in \operatorname{Isom}(\mathbb{R}^{d}), \;T = \varphi(2^{j}\operatorname{solid}(K_{\mathbf{1}})))\\&\quad \quad \Leftrightarrow D = \{ \operatorname{solid}(\operatorname{double}^{j}(t)) \mid t \in \operatorname{dissect}^{k - j}(\{ K_{o} \}) \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.isDissection_scaledChairs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $2^{j}S$ is the figure $S$ enlarged by the factor $2^{j}$ from the origin. The chair of scale $2^{k}$ can be cut into congruent chairs of scale $2^{j}$ in one way only, even if the pieces may be rotated, reflected and shifted by real amounts. For $j = 0$ the pieces are unit chairs.

A dilation reduces the claim to $j = 0$. The pieces are then lattice chairs by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.bijOn_image_solid`, and `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff` gives the tiling. In the plane the statement fails for $k \geq j + 2$, by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`.

**Definition 1.2 (Step-by-step dissections into congruent chairs).**

$$\begin{aligned}&\forall(d, k \in \mathbb{N})(o \in \mathbb{Z}^{d})(T : \mathbb{N} \to \operatorname{Set}(\operatorname{Set}(\mathbb{R}^{d}))), \;\operatorname{IsHierarchicalChairDissection}(k, o, T) \Leftrightarrow\\&\quad T_{k} = \{ \operatorname{solid}(\operatorname{double}^{k}(K_{o})) \}\\&\quad \land \;(\forall j \leq k, \;\operatorname{IsDissection}(T_{j}, \operatorname{solid}(\operatorname{double}^{k}(K_{o}))))\\&\quad \land \;(\forall j \leq k, \;\forall P \in T_{j}, \;\exists \varphi \in \operatorname{Isom}(\mathbb{R}^{d}), \;P = \varphi(2^{j}\operatorname{solid}(K_{\mathbf{1}})))\\&\quad \land \;(\forall j < k, \;\forall P \in T_{j + 1}, \;\exists S \subseteq T_{j}, \;\operatorname{union}(S) = P)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.IsHierarchicalChairDissection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pieces of level $j$ are congruent to the chair of scale $2^{j}$. Each piece of one level is cut into pieces of the next finer level.

**Theorem 1.3 (All scales at once).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(k \in \mathbb{N})(o \in Q_{d})(T : \mathbb{N} \to \operatorname{Set}(\operatorname{Set}(\mathbb{R}^{d}))),\\&\quad \operatorname{IsHierarchicalChairDissection}(k, o, T) \Leftrightarrow\\&\quad \quad \forall j \leq k, \;T_{j} = \{ \operatorname{solid}(\operatorname{double}^{j}(t)) \mid t \in \operatorname{dissect}^{k - j}(\{ K_{o} \}) \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.isHierarchicalChairDissection_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the intermediate chairs are required, uniqueness holds in every positive dimension, also in the plane. This is the counterpart of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isHierarchicalDissection_iff` for pieces in arbitrary position.

**Theorem 1.4 (Boxes have no dissection into chairs).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;3 \leq d)(n \in \mathbb{R}^{d}, \;\forall i, \;0 < n_{i})(\psi \in \operatorname{Isom}(\mathbb{R}^{d}))(D \subseteq \operatorname{Set}(\mathbb{R}^{d})),\\&\quad \neg \operatorname{IsChairDissection}(D, \psi(\{ p \in \mathbb{R}^{d} \mid \forall i, \;0 \leq p_{i} \leq n_{i} \}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.not_isChairDissection_image_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sides of the box may be any positive real numbers and the box may stand in any position.

Suppose there is a dissection. The unit cubes of the chairs fill the box, so by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.box_filled_by_cubes` the sides are integers and the pieces are lattice chairs. Consider an edge of the box. The piece at its end lies in a block of side two at the corner, and the next piece on the edge begins where this block ends. Otherwise the cubes around the two pieces would have at least four cells in common, and each of these cells would be missing from one of the two pieces. But each piece misses only one cell. So the edge is divided into sections of length two, and its length is even. The box is then the enlargement of the box with half the sides, and this smaller box also has a tiling by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn`. The sides cannot be halved forever.

The dimension matters. In the plane two L-trominoes form a rectangle with sides $2$ and $3$, and in dimension one the closed unit chair is an interval of length one.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.bijOn_image_solid`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.IsHierarchicalChairDissection`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.isDissection_scaledChairs_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.isHierarchicalChairDissection_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.not_isChairDissection_image_box`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isHierarchicalDissection_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.box_filled_by_cubes`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs](CongruentChairs.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling](Doubling.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece](ForcedPiece.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings](ForcedTilings.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes](UnitCubes.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs](CongruentChairs.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
