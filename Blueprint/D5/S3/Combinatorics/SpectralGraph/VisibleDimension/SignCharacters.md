# Sign Characters and Simple Eigenvalues

## Abstract

A transitive symmetry group on 2^r m points, with m odd, allows at most 2^r simple eigenvalues and at most 2^(r-1) (m+1) visible dimensions, and the equality case is a statement about multiplicities.

Let K be a real symmetric matrix with rows and columns indexed by a finite set X, and let a group G of symmetries act transitively on X. Every vertex then sees as many dimensions as K has distinct eigenvalues. Many different eigenvalues require many simple ones, that is, eigenvalues with a one-dimensional eigenspace.

A simple eigenvalue forces a sign rule on the group. Each symmetry maps the eigenspace, a line, to itself, so it multiplies the eigenvector by 1 or -1. This gives a homomorphism from G to {1,-1}. The eigenvector is nowhere zero because the group is transitive, so a symmetry that fixes a point has sign 1. The number of homomorphisms with this property bounds the number of simple eigenvalues.

For an odd number of points there is only the trivial homomorphism. A transitive symmetry group on m points, with m odd, therefore leaves one simple eigenvalue at most, and no vertex sees more than (m+1)/2 dimensions. The rotations of a polygon with m corners show that this value occurs.

**Definition 1.1 (Simple eigenvalues).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](K:\mathbb{R}^{X\times X}),\;S(K)=\{\mu \in \mathbb{R} \mid \operatorname{mult}\left(K, \mu\right)=1\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.simpleEigenvalues` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number mult(K,mu) is the dimension of the space of vectors f with K f = mu f.

**Definition 1.2 (Sign characters).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)],\\&\quad \operatorname{Sgn}\left(G, Y\right)=\{\varepsilon \in \operatorname{Hom}\left(G, \{1, -1\}\right) \mid \forall y \in Y,\;\forall g \in G,\;g\cdot y=y \Rightarrow \varepsilon(g)=1\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.signChars` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the homomorphisms to {1,-1} that are trivial on every point stabiliser. They form a group under multiplication.

**Definition 1.3 (The common kernel of the sign characters).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)],\;N(G,Y)=\{g \in G \mid \forall \varepsilon \in \operatorname{Sgn}\left(G, Y\right),\;\varepsilon(g)=1\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.signKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subgroup N(G,Y) is normal and contains every point stabiliser.

**Theorem 1.4 (The number of sign characters).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)][\operatorname{FiniteIndex}\left(N(G,Y)\right)],\\&\quad \lvert \operatorname{Sgn}\left(G, Y\right)\rvert=[G:N(G,Y)]\land(\exists k \in \mathbb{N},\;\lvert \operatorname{Sgn}\left(G, Y\right)\rvert=2^{k})\\&\quad \land(\forall y \in Y,\;\lvert \operatorname{Sgn}\left(G, Y\right)\rvert \text{ divides }\lvert G\cdot y\rvert),\quad G\cdot y=\{g\cdot y \mid g \in G\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.card_signChars` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bracket [G : N(G,Y)] denotes the index of the subgroup, which is assumed to be finite, and G y is the orbit of y. The assumption holds as soon as some orbit is finite, in particular for every action on a finite nonempty set. The stabiliser of a point of a finite orbit has finite index in G and is contained in N(G,Y).

The action does not have to be transitive. For a transitive action on a finite set the last condition says that the number of sign characters divides the number of points. The size of an infinite orbit is read as 0, and this case of the last condition has no content.

Every square lies in N(G,Y), so the quotient of G by N(G,Y) is a finite abelian group in which every element is its own inverse. Sgn(G,Y) is its character group, and both have the same order, a power of two. The stabiliser of y is contained in N(G,Y), and its index is the size of the orbit of y.

**Theorem 1.5 (The bound on the visible dimension).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Type})[\operatorname{Group}\left(G\right)][\operatorname{MulAction}\left(G, X\right)](K:\mathbb{R}^{X\times X})(r,m:\mathbb{N}),\\&\quad (G\text{ acts transitively on }X)\land(\forall x,y \in X,\;K(x,y)=K(y,x))\land(\forall g \in G,\;\forall x,y \in X,\;K(g\cdot x,g\cdot y)=K(x,y))\\&\quad \land m\text{ is odd } \land \lvert X\rvert=2^{r}\cdot m \Rightarrow \forall x \in X,\\&\quad \exists k \in \mathbb{N},\;k\leq r \land \lvert \operatorname{Sgn}\left(G, X\right)\rvert=2^{k} \land 2^{k}\text{ divides }\lvert X\rvert \land \lvert S(K)\rvert \leq 2^{k}\\&\quad \quad \land 2\cdot v_{x}(K)\leq \lvert X\rvert+2^{k} \land 2\cdot v_{x}(K)\leq 2^{r}\cdot(m+1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.visibleDim_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xiaogang Liu; Sanming Zhou (2022). *Eigenvalues of Cayley Graphs*. DOI: [10.37236/8569](https://doi.org/10.37236/8569). URL: <https://arxiv.org/abs/1809.09829>.

*Commentary.*

Different simple eigenvalues give different sign characters, so K has at most 2^k simple eigenvalues. Every other eigenvalue has multiplicity at least two. The multiplicities add up to the number of points, so the number of eigenvalues is at most (|X| + 2^k)/2. For a transitive group this number is the visible dimension of every vertex.

For the adjacency matrix of a vertex-transitive graph, with loops and parallel edges allowed, the bound 2^r on the number of simple eigenvalues is due to Sachs and Stiebitz (1982). The survey of Liu and Zhou on eigenvalues of Cayley graphs states it as Theorem 8, and the original paper was not consulted here.

Transitivity and symmetry of K are needed. On three points the bound is two dimensions. The end of a path with three vertices sees three dimensions, and so does every vertex for the cyclic shift of three points, which is invariant under rotations but not symmetric. These examples were checked by hand and are not compiled in Lean.

**Theorem 1.6 (Equality in the bound).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Type})[\operatorname{Group}\left(G\right)][\operatorname{MulAction}\left(G, X\right)](K:\mathbb{R}^{X\times X})(r,m:\mathbb{N}),\\&\quad (G\text{ acts transitively on }X)\land(\forall x,y \in X,\;K(x,y)=K(y,x))\land(\forall g \in G,\;\forall x,y \in X,\;K(g\cdot x,g\cdot y)=K(x,y))\\&\quad \land m\text{ is odd } \land \lvert X\rvert=2^{r}\cdot m \Rightarrow \forall x \in X,\\&\quad 2\cdot v_{x}(K)=2^{r}\cdot(m+1)\Leftrightarrow \lvert S(K)\rvert=2^{r} \land(\forall \mu \in \operatorname{spec}\left(K\right),\;\operatorname{mult}\left(K, \mu\right) \in\{1,2\})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.visibleDim_eq_max_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set spec(K) contains the eigenvalues of K. The largest visible dimension is reached exactly when there are as many simple eigenvalues as the bound allows and no eigenvalue has multiplicity three or more.

For m = 1 the condition says that all eigenvalues are simple, and then every vertex sees all 2^r dimensions.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.card_signChars`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.signChars`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.signKernel`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.simpleEigenvalues`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.visibleDim_bound`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.visibleDim_eq_max_iff`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition](SpectralDecomposition.md)
