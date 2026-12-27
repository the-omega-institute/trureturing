# Visible Dimension and Eigenspaces

## Abstract

The visible dimension of a vertex counts the eigenspaces in which its coordinate vector has a nonzero component, and under a transitive symmetry group it is the number of distinct eigenvalues.

Let X be a finite set and let K be a real matrix whose rows and columns are indexed by X. The elements of X are called vertices, and K(x,y) is read as the strength of the connection between x and y. A probe at the vertex x starts from the coordinate vector delta_x, which is 1 at x and 0 elsewhere, and applies K again and again. The visible dimension v_x(K) is the dimension of the space spanned by delta_x, K delta_x, K^2 delta_x and so on. It measures how much of the space R^X can be reached from the single vertex x.

The path with three vertices and unit weights shows that the answer depends on the vertex. K sends the middle vector to the sum of the two end vectors, and that sum back to twice the middle vector, so the middle vertex sees two dimensions. Each end sees all three.

The space R^X carries its standard inner product. For a real number mu, E_mu(K) is the space of vectors f with K f = mu f, and mult(K,mu) is its dimension, which is zero unless mu is an eigenvalue. The orthogonal projection of a vector onto a subspace E is written proj with index E, spec(K) is the set of real eigenvalues of K, and bars around a finite set denote the number of its elements.

**Definition 1.1 (Automorphisms of a matrix).**

$$\begin{aligned}&\forall(X:\operatorname{Type})(K:\mathbb{R}^{X\times X}),\\&\quad \operatorname{Aut}\left(K\right)=\{g \in \operatorname{Sym}\left(X\right) \mid \forall x,y \in X,\;K(g(x),g(y))=K(x,y)\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.autGroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sym(X) is the group of all permutations of X. For the adjacency matrix of a graph, Aut(K) is the automorphism group of the graph.

**Definition 1.2 (The visible dimension).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](K:\mathbb{R}^{X\times X})(x:X),\\&\quad v_{x}(K)=\operatorname{dim}\left(\operatorname{span}\{K^{j}\delta_{x} \mid j \in \mathbb{N}\}\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.visibleDim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the dimension of the Krylov space of the matrix K and the vector delta_x.

**Definition 1.3 (Eigenspaces).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](K:\mathbb{R}^{X\times X})(\mu:\mathbb{R}),\;E_{\mu}(K)=\{f \in \mathbb{R}^{X} \mid Kf=\mu f\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.eigSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subspace is zero when mu is not an eigenvalue.

**Definition 1.4 (Multiplicity of an eigenvalue).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](K:\mathbb{R}^{X\times X})(\mu:\mathbb{R}),\;\operatorname{mult}\left(K, \mu\right)=\operatorname{dim}\left(E_{\mu}(K)\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.mult` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An eigenvalue is called simple if its multiplicity is one and double if its multiplicity is two.

**Definition 1.5 (Permutation operators).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](\sigma:\operatorname{Sym}\left(X\right))(f:\mathbb{R}^{X})(x:X),\;(P_{\sigma}f)(x)=f(\sigma^{-1}(x))\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.permOp` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The operator moves the value of f at a vertex to the image of that vertex. It preserves the inner product and sends delta_x to delta at sigma(x).

**Theorem 1.6 (The visible dimension counts eigenspaces).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](K:\mathbb{R}^{X\times X}),\\&\quad (\forall x,y \in X,\;K(x,y)=K(y,x))\Rightarrow\\&\quad \forall x \in X,\;v_{x}(K)=\lvert\{\mu \in \mathbb{R} \mid \operatorname{proj}_{E_{\mu}(K)}(\delta_{x})\neq 0\}\rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.visibleDim_eq_ncard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split delta_x into its components in the eigenspaces of K. The nonzero components are linearly independent, and K multiplies the component for mu by mu. A Vandermonde determinant shows that the powers of K separate the components, so the span contains each of them. The dimension is therefore the number of nonzero components. This is standard linear algebra.

The matrix has to be symmetric. If the only nonzero entry of a matrix on two vertices is K(1,2) = 1, then delta_2 and K delta_2 = delta_1 are independent, so the second vertex sees two dimensions, but 0 is the only eigenvalue. This example was checked by hand and is not compiled in Lean.

**Theorem 1.7 (Every vertex carries the same spectral weight).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Type})[\operatorname{Group}\left(G\right)][\operatorname{MulAction}\left(G, X\right)](K:\mathbb{R}^{X\times X}),\\&\quad (G\text{ acts transitively on }X)\land(\forall g \in G,\;\forall x,y \in X,\;K(g\cdot x,g\cdot y)=K(x,y))\Rightarrow\\&\quad \forall \mu \in \mathbb{R},\;\forall x \in X,\;\Vert \operatorname{proj}_{E_{\mu}(K)}(\delta_{x})\Vert^{2}=\frac{\operatorname{mult}\left(K, \mu\right)}{\lvert X\rvert}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.norm_sq_proj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summed over all vertices, the left side is the trace of the projection, which equals mult(K,mu). The symmetries map the eigenspace to itself and carry any coordinate vector to any other one, so all vertices contribute the same amount. The matrix does not have to be symmetric.

Transitivity is needed. On the path with three vertices the eigenvalue 0 has the eigenvector (1, 0, -1) and multiplicity one, but the component of the middle vertex is zero. This example was checked by hand and is not compiled in Lean.

**Theorem 1.8 (Visible dimension under a transitive symmetry group).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Type})[\operatorname{Group}\left(G\right)][\operatorname{MulAction}\left(G, X\right)](K:\mathbb{R}^{X\times X}),\\&\quad (G\text{ acts transitively on }X)\land(\forall x,y \in X,\;K(x,y)=K(y,x))\land(\forall g \in G,\;\forall x,y \in X,\;K(g\cdot x,g\cdot y)=K(x,y))\Rightarrow\\&\quad \forall x \in X,\;v_{x}(K)=\lvert \operatorname{spec}\left(K\right)\rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.visibleDim_eq_card_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

By the previous theorem, every eigenspace has a nonzero component at every vertex, so nothing is invisible and the count of the first theorem runs over all eigenvalues.

Both assumptions are needed. The cyclic shift of three vertices commutes with all rotations, and every vertex sees three dimensions, but its only real eigenvalue is 1. The path with three vertices is symmetric and has three eigenvalues, and its middle vertex sees two dimensions. These examples were checked by hand and are not compiled in Lean.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.autGroup`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.eigSpace`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.mult`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.norm_sq_proj`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.permOp`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.visibleDim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.visibleDim_eq_card_spectrum`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.visibleDim_eq_ncard`
