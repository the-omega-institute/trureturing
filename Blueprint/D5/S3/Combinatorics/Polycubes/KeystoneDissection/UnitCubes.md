# Unit Cubes That Fill a Region

## Abstract

Unit cubes in arbitrary position that fill a box, or any region without straight lines whose boundary points have an integer coordinate, are cubes of the integer lattice.

Pack a rectangular box with unit cubes, without gaps. May some of the cubes be tilted? May they be shifted against each other by a fraction of a unit? In a box neither is possible.

Points of $\mathbb{R}^{d}$ carry the Euclidean distance. A unit cube in arbitrary position is an image $\varphi([0, 1]^{d})$ under an isometry $\varphi$ of $\mathbb{R}^{d}$, that is, under a rotation or reflection followed by a translation. The set of all isometries is $\operatorname{Isom}(\mathbb{R}^{d})$. For a set $S$ of points, $\operatorname{int}(S)$ is its interior and $\operatorname{bd}(S)$ its boundary. The set $\operatorname{union}(C)$ is the union of the members of a set $C$ of figures.

**Theorem 1.1 (Cubes that fill a region without lines).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(C \subseteq \operatorname{Set}(\mathbb{R}^{d})),\\&\quad (\forall S \in C, \;\exists \varphi \in \operatorname{Isom}(\mathbb{R}^{d}), \;S = \varphi([0, 1]^{d}))\\&\quad \land \;(\forall S, T \in C, \;S \neq T \Rightarrow \operatorname{Disjoint}(\operatorname{int}(S), \operatorname{int}(T)))\\&\quad \land \;(\forall p, v \in \mathbb{R}^{d}, \;v \neq 0 \Rightarrow \exists s \in \mathbb{R}, \;\neg(p + sv \in \operatorname{union}(C)))\\&\quad \land \;(\forall p \in \operatorname{bd}(\operatorname{union}(C)), \;\exists i, \;p_{i} \in \mathbb{Z})\\&\quad \quad \Rightarrow \forall S \in C, \;\exists x \in \mathbb{Z}^{d}, \;S = x + [0, 1]^{d}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.exists_eq_int_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The third line says that the region contains no complete straight line, the fourth that every boundary point has an integer coordinate. Unions of lattice cubes satisfy the fourth condition. The number of cubes may be infinite.

Outline of the proof. Let $v$ be a normal vector of a facet of some cube, and suppose that $v$ is not parallel to a coordinate axis. Choose all cubes that have a facet with normal $v$. Apart from a null set, the lines in direction $v$ leave a chosen cube only through such facets. The other cubes and the boundary of the region have no facet with this normal, so almost no line in direction $v$ passes from a chosen cube to a cube of a different kind or out of the region. But every line leaves the region. Hence all cubes are parallel to the coordinate axes. The same argument, applied to the cubes whose corners have a given fractional part in one coordinate, shows that the corners are integral.

Both conditions on the region are needed. The strip $[0, 1] \times \mathbb{R}$ contains a line, all its boundary points have an integer coordinate, and it is filled by the squares $[0, 1] \times [n + 1/2, n + 3/2]$ with $n \in \mathbb{Z}$. A single tilted cube contains no line, but its boundary has points without integer coordinates.

**Theorem 1.2 (Boxes filled by unit cubes).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(n \in \mathbb{R}^{d})(C \subseteq \operatorname{Set}(\mathbb{R}^{d})),\\&\quad (\forall S \in C, \;\exists \varphi \in \operatorname{Isom}(\mathbb{R}^{d}), \;S = \varphi([0, 1]^{d}))\\&\quad \land \;(\forall S, T \in C, \;S \neq T \Rightarrow \operatorname{Disjoint}(\operatorname{int}(S), \operatorname{int}(T)))\\&\quad \land \;(\forall i, \;0 < n_{i}) \land \operatorname{union}(C) = \{ p \in \mathbb{R}^{d} \mid \forall i, \;0 \leq p_{i} \leq n_{i} \}\\&\quad \quad \Rightarrow (\forall i, \;n_{i} \in \mathbb{Z}) \land \forall S \in C, \;\exists x \in \mathbb{Z}^{d}, \;S = x + [0, 1]^{d}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.box_filled_by_cubes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sides of the box are arbitrary positive real numbers at first. That they are integers is part of the conclusion. No finiteness is assumed; it follows from the volume.

As before all cubes are parallel to the axes. A generic line in the direction of an axis then passes through the box in a segment that is composed of pieces of length one, so the side of the box in this direction is an integer. Now the previous theorem applies.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.box_filled_by_cubes`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.exists_eq_int_cube`
