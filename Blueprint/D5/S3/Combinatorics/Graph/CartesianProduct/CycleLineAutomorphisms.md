# Automorphisms of products of cycles and lines

## Abstract

The automorphisms of a finite product of cycles and lines are the compositions of translations, reflections of single directions and permutations of directions of equal length, unless a factor of length four occurs together with another factor of length two or four.

A chessboard whose opposite sides are glued is a product of two cycles, and the grid of all points with integer coordinates is a product of lines. This page determines all symmetries of such graphs.

Let $I$ be a set of directions, and let every direction $e$ have a length $L_{e}$. The points of the product of cycles $\mathbb{T}_{L}$ have a coordinate $x_{e} \in \mathbb{Z}/L_{e}$ for every direction. The length $0$ is allowed and gives the line, because $\mathbb{Z}/0=\mathbb{Z}$. Two points are adjacent if they differ by one step in one direction.

Some symmetries are obvious: one may translate all points, reflect single coordinates, and exchange directions of equal length. The question is whether there are others. A cycle of length four is the product of two edges, so its edges can be exchanged with the edges of another direction of length two, or of another cycle of length four. This turns out to be the only exception. The result is an instance of a classical theorem of Imrich and Miller, which describes the automorphisms of a connected Cartesian product by the automorphisms and the permutations of its prime factors. Here it is proved directly, in explicit coordinates.

**Definition 1.1 (Points).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N}),\;\mathbb{T}_{L}=\prod_{e \in I} \mathbb{Z}/L_{e}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.Torus` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A point has one coordinate for every direction. If all lengths are $0$, the points are those with integer coordinates.

**Definition 1.2 (Unit steps).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N})(e, f : I),\;\operatorname{u}_{e} \in \mathbb{T}_{L} \land (\operatorname{u}_{e})_{e}=1 \land (f \neq e \Rightarrow (\operatorname{u}_{e})_{f}=0)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.unit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adding $\operatorname{u}_{e}$ is one step in the direction $e$.

**Definition 1.3 (Adjacency).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N})(x, y : \mathbb{T}_{L}),\\&\quad x \sim y \Leftrightarrow x \neq y \land \exists (e : I),\;y=x+\operatorname{u}_{e} \lor x=y+\operatorname{u}_{e}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.torusGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The graph is the Cartesian product of cycles and lines. A direction of length $2$ gives one edge, and a direction of length $1$ gives nothing.

**Theorem 1.4 (Which points are joined by a path).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N})(x, y : \mathbb{T}_{L}),\\&\quad \operatorname{Reachable}(x, y) \Leftrightarrow \operatorname{Finite}(\{e \in I \mid x_{e} \neq y_{e}\})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.reachable_iff` (`✓ std3`). ∎

*Citation.* Ehsan Estaji, Wilfried Imrich, Rafał Kalinowski, Monika Pilśniak, and Thomas Tucker (2017). *Distinguishing Cartesian products of countable graphs*. DOI: [10.7151/dmgt.1902](https://doi.org/10.7151/dmgt.1902). URL: <https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=1902>.

*Commentary.*

A path changes only finitely many coordinates, and finitely many coordinates can be corrected one after the other. With finitely many directions the graph is connected. With infinitely many directions, all of length at least two or zero, it is not.

**Definition 1.5 (Affine maps).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N})(P : \operatorname{Perm}(I))(\varepsilon : I \to \{1, -1\})(a, x : \mathbb{T}_{L}),\\&\quad (\forall (e : I),\;L_{P(e)}=L_{e}) \Rightarrow \forall (e : I),\;\operatorname{A}_{P, \varepsilon, a}(x)_{P(e)}=a_{P(e)}+\varepsilon_{e}x_{e}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinate $x_{e}$ gets the sign $\varepsilon_{e}$ and moves to the direction $P(e)$, which has the same length. Then $a$ is added.

**Theorem 1.6 (Affine maps are the maps with constant increments).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(P : \operatorname{Perm}(I))(\varepsilon : I \to \{1, -1\})(a : \mathbb{T}_{L})(f : \mathbb{T}_{L} \to \mathbb{T}_{L}),\\&\quad (\forall (e : I),\;L_{P(e)}=L_{e}) \Rightarrow\\&\quad (f=\operatorname{A}_{P, \varepsilon, a} \Leftrightarrow f(0)=a \land \forall (x : \mathbb{T}_{L})(e : I),\;f(x+\operatorname{u}_{e})=f(x)+\varepsilon_{e}\operatorname{u}_{P(e)})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.eq_affine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With finitely many directions, a map of the points to themselves is affine exactly if every step in the direction $e$, wherever it is made, becomes the same step $\varepsilon_{e}\operatorname{u}_{P(e)}$. It is not assumed that the map is a bijection; this follows. In this form the structure of an automorphism is found below.

**Theorem 1.7 (When two affine maps are equal).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N})(P, P' : \operatorname{Perm}(I))(\varepsilon, \varepsilon' : I \to \{1, -1\})(a, a' : \mathbb{T}_{L}),\\&\quad (\forall (e : I),\;L_{P(e)}=L_{e}=L_{P'(e)}) \Rightarrow\\&\quad (\operatorname{A}_{P, \varepsilon, a}=\operatorname{A}_{P', \varepsilon', a'} \Leftrightarrow a=a' \land \forall (e : I),\;L_{e} \neq 1 \Rightarrow\\&\quad \quad P(e)=P'(e) \land (L_{e} \neq 2 \Rightarrow \varepsilon_{e}=\varepsilon_{e}'))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine_eq_affine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An affine map determines the translation, the permutation of the directions and the signs, with two exceptions. In a direction of length $1$ all points have the same coordinate, so neither its place nor its sign matters. In a direction of length $2$ the sign does not matter, because $-1=1$. The set of directions may be infinite.

**Theorem 1.8 (All automorphisms).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N}),\;(\forall (e, f : I),\;e \neq f \land L_{e}=4 \Rightarrow L_{f} \neq 2 \land L_{f} \neq 4) \Rightarrow\\&\quad \forall (\sigma : \operatorname{Perm}(\mathbb{T}_{L})),\;(\forall (x, y : \mathbb{T}_{L}),\;\sigma(x) \sim \sigma(y) \Leftrightarrow x \sim y) \Leftrightarrow\\&\quad \quad \exists (P : \operatorname{Perm}(I))(\varepsilon : I \to \{1, -1\})(a : \mathbb{T}_{L}),\;(\forall (e : I),\;L_{P(e)}=L_{e}) \land \sigma=\operatorname{A}_{P, \varepsilon, a}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.automorphism_iff` (`✓ std3`). ∎

*Citation.* Ehsan Estaji, Wilfried Imrich, Rafał Kalinowski, Monika Pilśniak, and Thomas Tucker (2017). *Distinguishing Cartesian products of countable graphs*. DOI: [10.7151/dmgt.1902](https://doi.org/10.7151/dmgt.1902). URL: <https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=1902>.

*Commentary.*

Suppose that no direction of length $4$ occurs together with another direction of length $2$ or $4$. Then the automorphisms are exactly the affine maps. By the previous theorem each of them is described essentially once.

Two steps in different directions from a point $x$ span exactly one square of the graph. An automorphism carries squares to squares, so it moves opposite sides of a square in the same way, provided that it carries steps in different directions to steps in different directions. This follows from the lengths. If $L_{e}$ is not $2$ or $4$, then $x+\operatorname{u}_{e}$ and $x-\operatorname{u}_{e}$ have only the neighbour $x$ in common, so they are carried to opposite steps in one direction, and no other step has room there. Two directions of length $2$ could only be carried into a cycle of length $4$, which is excluded. Hence the step in the direction $e$ becomes the same step at every point, and the automorphism is affine by `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.eq_affine_iff`.

One direction of length $4$ is allowed, for instance alone or together with a triangle. With another direction of length $2$ or $4$ the statement fails, because a cycle of length four is the product of two edges, and one of them can be exchanged with an edge of the other direction. The product with the lengths $4$ and $2$ is the graph of the cube. It has $48$ automorphisms, and $16$ of them are affine. The product with the lengths $4$ and $4$ has $384$ automorphisms, and $128$ of them are affine. In these cases one first writes every cycle of length four as a product of two edges; see `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism`.

For a single cycle of even length at least $4$ it is already proved in `D5/S3/Geometry/KozakiKakeiCycle.dihedral_of_preserves_adjacency` that every automorphism is affine. There the points are the numbers below $2m$, and the affine maps are called rotations and reflections.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.Torus`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine_eq_affine_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.automorphism_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.eq_affine_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.eq_affine_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.reachable_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.torusGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.unit`
- Truth anchor: `D5/S3/Geometry/KozakiKakeiCycle.dihedral_of_preserves_adjacency`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism`
