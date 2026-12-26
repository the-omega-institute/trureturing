# Full Visibility

## Abstract

A vertex of a real symmetric matrix with a transitive symmetry group sees all dimensions exactly when the matrix is w(x+y) on a vector space over the field with two elements and the Walsh transform of w is injective; the symmetry group then acts by the translations.

Let K be a real symmetric matrix with rows and columns indexed by a finite set X. A vertex x sees all dimensions if the vectors delta_x, K delta_x, K^2 delta_x and so on span R^X. Symmetry works against this, because vectors obtained from delta_x are unchanged by every symmetry that fixes x. This section describes all matrices for which a transitive symmetry group and full visibility occur together.

The answer is rigid. The number of points is a power of two, the points can be labelled by binary words, and the entry K(x,y) depends only on the bitwise sum of the two labels. The function w that gives the entry has a Walsh transform, the sum of w(t) (-1)^(xi(t)) over all words t, and this transform takes different values at different linear forms xi.

The smallest example with more than two points has the four words 00, 01, 10 and 11 and the weights w(01) = 1 and w(10) = 2, with all other weights zero. This is a cycle of length four whose sides have the weights 1, 2, 1, 2.

**Theorem 1.1 (Three descriptions of full visibility).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Type})[\operatorname{Group}\left(G\right)][\operatorname{MulAction}\left(G, X\right)](K:\mathbb{R}^{X\times X}),\\&\quad (G\text{ acts transitively on }X)\land(\forall x,y \in X,\;K(x,y)=K(y,x))\land(\forall g \in G,\;\forall x,y \in X,\;K(g\cdot x,g\cdot y)=K(x,y))\Rightarrow \forall x \in X,\\&\quad (v_{x}(K)=\lvert X\rvert \Leftrightarrow(\forall \mu \in \operatorname{spec}\left(K\right),\;\operatorname{mult}\left(K, \mu\right)=1))\\&\quad \land(v_{x}(K)=\lvert X\rvert \Leftrightarrow(\exists r \in \mathbb{N},\;\exists e:X\to \mathbb{F}_{2}^{r},\;\exists w:\mathbb{F}_{2}^{r}\to \mathbb{R},\;e\text{ is bijective } \land \lvert X\rvert=2^{r} \land(\forall x,y \in X,\;K(x,y)=w(e(x)+e(y)))\\&\quad \quad \land \widehat{w}\text{ is injective }))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility.fullVisibility_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xiaogang Liu; Sanming Zhou (2022). *Eigenvalues of Cayley Graphs*. DOI: [10.37236/8569](https://doi.org/10.37236/8569). URL: <https://arxiv.org/abs/1809.09829>.

*Commentary.*

Here spec(K) is the set of eigenvalues, mult(K,mu) is the dimension of the eigenspace of mu, and w with a hat is the Walsh transform on the linear forms of F_2^r.

Each vertex sees as many dimensions as there are eigenvalues, so full visibility means that all eigenvalues are simple. Every symmetry then multiplies each eigenvector by 1 or -1. Hence all symmetries are their own inverses and commute, and a transitive group of this kind acts like the translations of a vector space over F_2.

For graphs in which loops and parallel edges are allowed, Sachs and Stiebitz (1982) proved that a vertex-transitive graph with only simple eigenvalues has 2^r vertices and an automorphism group in which every element is its own inverse. With more than two vertices such a graph must have parallel edges, so for simple graphs this happens only on one or two vertices. The survey of Liu and Zhou on eigenvalues of Cayley graphs states this as Theorem 12. The original paper was not consulted here.

Both assumptions on K are needed. The path with three vertices is symmetric and has three simple eigenvalues, but no transitive symmetry group. The cyclic shift of three points is invariant under rotations and lets every vertex see all three dimensions, but it is not symmetric. In both cases the number of points is not a power of two. These examples were checked by hand and are not compiled in Lean.

**Theorem 1.2 (Full visibility determines the symmetry group).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Type})[\operatorname{Group}\left(G\right)][\operatorname{MulAction}\left(G, X\right)](K:\mathbb{R}^{X\times X})(x_{0}:X),\\&\quad (G\text{ acts transitively on }X)\land(\forall x,y \in X,\;K(x,y)=K(y,x))\land(\forall g \in G,\;\forall x,y \in X,\;K(g\cdot x,g\cdot y)=K(x,y))\land v_{x_{0}}(K)=\lvert X\rvert \Rightarrow\\&\quad \exists r \in \mathbb{N},\;\exists e:X\to \mathbb{F}_{2}^{r},\;\exists w:\mathbb{F}_{2}^{r}\to \mathbb{R},\;e\text{ is bijective } \land \lvert X\rvert=2^{r} \land(\forall x,y \in X,\;K(x,y)=w(e(x)+e(y)))\\&\quad \quad \land \widehat{w}\text{ is injective }\\&\quad \quad \land(\forall \sigma \in \operatorname{Sym}\left(X\right),\;\sigma \in \operatorname{Aut}\left(K\right) \Leftrightarrow(\exists t \in \mathbb{F}_{2}^{r},\;\forall x \in X,\;e(\sigma(x))=t+e(x)))\\&\quad \quad \land(\forall \sigma \in \operatorname{Aut}\left(K\right),\;\exists g \in G,\;\forall x \in X,\;g\cdot x=\sigma(x))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility.fullVisibility_group` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sym(X) is the group of permutations of X, Aut(K) consists of the permutations that preserve all entries of K, and w with a hat is the Walsh transform of w. The theorem says that Aut(K) has exactly 2^r elements, the translations of the labels, and that a transitive group G of symmetries realises all of them. No smaller group of symmetries is transitive, and no larger one preserves K.

The group G itself can be larger than Aut(K) if some of its elements fix all points.

The converse is false. Take the eight binary words of length three and give the weights 1, 2 and 3 to the three unit vectors and the weight 0 to all other words. The three weights are different, so an automorphism that fixes one word fixes its neighbours and hence all words, and Aut(K) consists of the eight translations. But 1 + 2 - 3 = 0, the transform has only seven different values, and no vertex sees more than seven dimensions. This example was checked by hand and is not compiled in Lean.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility.fullVisibility_group`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility.fullVisibility_tfae`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices](TranslationMatrices.md)
