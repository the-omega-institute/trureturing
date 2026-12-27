# Chairs in Arbitrary Position

## Abstract

Rotated, reflected and arbitrarily shifted copies of a chair that fill a region of lattice cubes without straight lines are always chairs of the lattice.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

Points of $\mathbb{R}^{d}$ carry the Euclidean distance. A unit cube in arbitrary position is an image $\varphi([0, 1]^{d})$ under an isometry $\varphi$ of $\mathbb{R}^{d}$, that is, under a rotation or reflection followed by a translation. The set of all isometries is $\operatorname{Isom}(\mathbb{R}^{d})$. For a set $S$ of points, $\operatorname{int}(S)$ is its interior. The set $\operatorname{union}(D)$ is the union of the members of a set $D$ of figures.

In the lattice setting chairs are sets of cells and move by integer vectors only. In space one may turn the pieces and shift them by any real amount. This section shows that nothing new arises.

**Definition 1.1 (The unit cube of a cell).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(x \in \mathbb{Z}^{d}), \;\operatorname{cube}(x) = \{ p \in \mathbb{R}^{d} \mid \forall i, \;x_{i} \leq p_{i} \leq x_{i} + 1 \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.cube` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the closed cube with side one and smallest corner $x$.

**Definition 1.2 (The closed region of a set of cells).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(X \subseteq \mathbb{Z}^{d}), \;\operatorname{solid}(X) = \{ p \in \mathbb{R}^{d} \mid \exists x \in X, \;p \in \operatorname{cube}(x) \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.solid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set $\operatorname{solid}(K_{o})$ is the closed unit chair with notch $o$. Different sets of cells have different closed regions.

**Definition 1.3 (Dissections of a region).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(D \subseteq \operatorname{Set}(\mathbb{R}^{d}))(R \subseteq \mathbb{R}^{d}), \;\operatorname{IsDissection}(D, R) \Leftrightarrow\\&\quad (\forall S, T \in D, \;S \neq T \Rightarrow \operatorname{Disjoint}(\operatorname{int}(S), \operatorname{int}(T))) \land \operatorname{union}(D) = R\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.IsDissection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Different pieces may touch along their boundaries.

**Definition 1.4 (Dissections into congruent chairs).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(D \subseteq \operatorname{Set}(\mathbb{R}^{d}))(R \subseteq \mathbb{R}^{d}), \;\operatorname{IsChairDissection}(D, R) \Leftrightarrow\\&\quad \operatorname{IsDissection}(D, R) \land \forall T \in D, \;\exists \varphi \in \operatorname{Isom}(\mathbb{R}^{d}), \;T = \varphi(\operatorname{solid}(K_{\mathbf{1}}))\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.IsChairDissection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All closed unit chairs are congruent, so the choice of the notch $\mathbf{1}$ does not matter.

**Theorem 1.5 (Copies of lattice figures are aligned).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(X \subseteq \mathbb{Z}^{d})(D \subseteq \operatorname{Set}(\mathbb{R}^{d})),\\&\quad (\forall p, v \in \mathbb{R}^{d}, \;v \neq 0 \Rightarrow \exists s \in \mathbb{R}, \;\neg(p + sv \in \operatorname{solid}(X)))\\&\quad \land \;\operatorname{IsDissection}(D, \operatorname{solid}(X))\\&\quad \land \;(\forall T \in D, \;\exists \varphi \in \operatorname{Isom}(\mathbb{R}^{d}), \;\exists P \subseteq \mathbb{Z}^{d}, \;T = \varphi(\operatorname{solid}(P)))\\&\quad \quad \Rightarrow \forall T \in D, \;\exists P \subseteq \mathbb{Z}^{d}, \;T = \operatorname{solid}(P)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.exists_eq_solid_of_isDissection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The region is a union of lattice cubes and contains no complete straight line. The pieces are congruent copies of arbitrary unions of lattice cubes, which may differ from piece to piece. Then each piece is itself a union of cubes of the lattice. The statement applies to all polycubes, not only to chairs.

The proof cuts every piece into its unit cubes. These fill the region, and `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.exists_eq_int_cube` shows that they are lattice cubes.

The hypothesis on lines cannot be dropped. In the strip $[0, 1] \times \mathbb{R}$ the unit squares can be shifted along the strip by one half.

**Theorem 1.6 (Regions bounded on one side contain no line).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(X \subseteq \mathbb{Z}^{d}),\\&\quad (\forall i, \;\operatorname{BddBelow}(\{ z_{i} \mid z \in X \}) \lor \operatorname{BddAbove}(\{ z_{i} \mid z \in X \})) \Rightarrow\\&\quad \quad \forall p, v \in \mathbb{R}^{d}, \;v \neq 0 \Rightarrow \exists s \in \mathbb{R}, \;\neg(p + sv \in \operatorname{solid}(X))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.exists_notMem_solid_of_halfBounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A line with direction $v$ is unbounded on both sides in each coordinate $i$ with $v_{i} \neq 0$. This gives many examples for the other statements of this section, among them all finite sets and the orthant.

**Theorem 1.7 (Dissections into congruent chairs are lattice tilings).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(X \subseteq \mathbb{Z}^{d}),\\&\quad (\forall p, v \in \mathbb{R}^{d}, \;v \neq 0 \Rightarrow \exists s \in \mathbb{R}, \;\neg(p + sv \in \operatorname{solid}(X))) \Rightarrow\\&\quad \quad \operatorname{BijOn}(\tau \mapsto \{ \operatorname{solid}(T) \mid T \in \tau \}, \{ \tau \mid \operatorname{IsTiling}(\tau, X) \},\\&\quad \quad \quad \{ D \mid \operatorname{IsChairDissection}(D, \operatorname{solid}(X)) \})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.bijOn_image_solid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

$\operatorname{BijOn}(f, A, B)$ says that $f$ restricts to a bijection from $A$ onto $B$. Each tiling of $X$ by unit chairs gives a dissection of the closed region, and every dissection of the closed region into congruent chairs, turned and shifted in any way, arises from exactly one tiling.

All results on tilings of such regions therefore hold for pieces in arbitrary position. For $d \geq 1$, $d \neq 2$ the cube of side $2^{k}$ without one unit cube and the orthant have exactly one dissection into congruent unit chairs, by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff` and `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_orthant_iff`. In the plane there are exactly $409$ dissections of the L-tromino of scale four into congruent L-trominoes.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.IsChairDissection`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.IsDissection`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.bijOn_image_solid`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.cube`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.exists_eq_solid_of_isDissection`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.exists_notMem_solid_of_halfBounded`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.solid`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_orthant_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.exists_eq_int_cube`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece](ForcedPiece.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes](UnitCubes.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
