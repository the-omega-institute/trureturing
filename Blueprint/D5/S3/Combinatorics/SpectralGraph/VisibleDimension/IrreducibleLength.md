# The Range of the Visible Dimension under a Group Action

## Abstract

For a transitive group action the visible dimensions of invariant real symmetric matrices are exactly the integers from one to the number of irreducible real summands of the permutation representation.

Let a group G act on a finite set Y. A matrix K with rows and columns indexed by Y is invariant if K(g x, g y) = K(x,y) for all g, x and y. Its visible dimension v_y(K) at a vertex y is the dimension of the span of delta_y, K delta_y, K^2 delta_y and so on. This section determines which values it can take when the group is prescribed.

The group acts on R^Y by moving coordinates. A subspace that is mapped to itself by all of G is a subrepresentation, and Sub_G(R^Y) is the set of all of them. A nonzero subrepresentation is irreducible if it contains no other subrepresentation except zero. R^Y is a direct sum of irreducible subrepresentations. The number of summands does not depend on the decomposition and is written l(G,Y).

For the rotations of a regular polygon with n corners the number l(G,Y) is n/2 + 1, rounded down. For the group of all permutations of at least two points it is two, the summands being the constant vectors and the vectors with sum zero.

**Definition 1.1 (The permutation representation).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Fintype}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)](g:G)(f:\mathbb{R}^{Y})(y:Y),\;(\pi(g)f)(y)=f(g^{-1}\cdot y)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.permRep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The operator pi(g) preserves the inner product and sends delta_y to delta at g y.

**Definition 1.2 (The number of irreducible real summands).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Fintype}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)],\;\ell(G,Y)=\operatorname{length}_{\mathbb{R}[G]}(\mathbb{R}^{Y})\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.irrLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the length of R^Y as a module over the group algebra R[G], that is, the number of steps in a longest strictly increasing chain of subrepresentations. The first theorem below identifies it with the number of irreducible summands.

**Theorem 1.3 (Decomposition into irreducible representations).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Fintype}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)],\\&\quad (\exists U:\operatorname{Fin}\left(\ell(G,Y)\right)\to \operatorname{Sub}_{G}(\mathbb{R}^{Y}),\;\mathbb{R}^{Y}\text{ is the direct sum of the }U_{i} \land(\forall i \in \operatorname{Fin}\left(\ell(G,Y)\right),\;U_{i}\text{ is irreducible }))\\&\quad \land(\forall(I:\operatorname{Type})[\operatorname{DecidableEq}\left(I\right)](U:I\to \operatorname{Sub}_{G}(\mathbb{R}^{Y})),\\&\quad \quad \mathbb{R}^{Y}\text{ is the direct sum of the }U_{i} \land(\forall i \in I,\;U_{i}\text{ is irreducible })\Rightarrow\\&\quad \quad I\text{ is finite } \land \lvert I\rvert=\ell(G,Y))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.irreducible_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The orthogonal complement of a subrepresentation is again a subrepresentation, so R^Y can be split until all pieces are irreducible. The number of pieces is the length of the module, by the Jordan-Hoelder theorem. The group may be infinite, because only its action on the finite set Y matters.

**Theorem 1.4 (All values up to the length occur).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Fintype}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)][\operatorname{DecidableEq}\left(Y\right)],\\&\quad (G\text{ acts transitively on }Y)\Rightarrow \forall y \in Y,\\&\quad \{v_{y}(K)\mid K \in \mathbb{R}^{Y\times Y},\;(\forall x,z \in Y,\;K(x,z)=K(z,x)),\;(\forall g \in G,\;\forall x,z \in Y,\;K(g\cdot x,g\cdot z)=K(x,z))\}\\&\quad =\{v \in \mathbb{N} \mid 1\leq v\leq \ell(G,Y)\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.range_visibleDim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an invariant symmetric matrix the eigenspaces are subrepresentations, orthogonal to each other, and v_y(K) is their number. It is at least one and at most l(G,Y). In the other direction, take an orthogonal decomposition into irreducible subrepresentations and let K act on each piece as multiplication by a number. Choosing these numbers with exactly v different values gives an invariant symmetric matrix with visible dimension v.

The action has to be transitive. Let all permutations of three points act on these points and on a fourth point that stays fixed. There are three irreducible summands, but the vectors K^j delta_y for the fixed point y are constant on the three other points, so y sees at most two dimensions. This example was checked by hand and is not compiled in Lean.

**Theorem 1.5 (A vertex sees at most as many dimensions as its stabiliser has orbits).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Fintype}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)][\operatorname{DecidableEq}\left(Y\right)](K:\mathbb{R}^{Y\times Y}),\\&\quad (\forall g \in G,\;\forall x,z \in Y,\;K(g\cdot x,g\cdot z)=K(x,z))\Rightarrow\\&\quad \forall y \in Y,\;v_{y}(K)\leq \lvert Y/G_{y}\rvert,\quad G_{y}=\{g \in G \mid g\cdot y=y\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.visibleDim_le_card_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Criscuolo; Chung-Mo Kwok; Abbe Mowshowitz; Roberto Tortora (1980). *The group and the minimal polynomial of a graph*. DOI: [10.1016/0095-8956(80)90086-6](https://doi.org/10.1016/0095-8956(80)90086-6).

*Commentary.*

Y/G_y is the set of orbits of the stabiliser of y. The stabiliser fixes delta_y and commutes with K, so every vector K^j delta_y is constant on its orbits. The functions with this property form a space whose dimension is the number of orbits. Neither transitivity nor symmetry of K is assumed.

For the adjacency matrix of a graph and a transitive group of automorphisms, Criscuolo, Kwok, Mowshowitz and Tortora proved in 1980 that the degree of the minimal polynomial is at most the number of orbits of a point stabiliser.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.irrLength`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.irreducible_decomposition`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.permRep`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.range_visibleDim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.visibleDim_le_card_orbits`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition](SpectralDecomposition.md)
