# The tree of lattice classes in the p-adic plane

## Abstract

The classes of lattices in the p-adic plane, taken up to scaling, form a tree; the distance between two classes is the valuation of a determinant minus twice the least valuation of a matrix entry.

Let $p$ be a prime. The field $\mathbb{Q}_{p}$ of $p$-adic numbers carries the absolute value $\lvert x \rvert=p^{-\operatorname{v}(x)}$, where the valuation $\operatorname{v}(x)$ is the exponent of $p$ in $x$. The numbers of absolute value at most one form the ring $\mathbb{Z}_{p}$ of $p$-adic integers.

A lattice in the plane $\mathbb{Q}_{p}^{2}$ is a finitely generated $\mathbb{Z}_{p}$-submodule that spans the plane. Vectors are written as rows, and matrices act on the right.

**Definition 1.1 (The standard lattice).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))],\;\mathbb{Z}_{p}^{2}=\{(x, y) \in \mathbb{Q}_{p}^{2} \mid \lvert x \rvert \leq 1 \land \lvert y \rvert \leq 1\}\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.stdLattice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the vectors with integral coordinates.

**Definition 1.2 (Moving a submodule by a matrix).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](N : \operatorname{Mat}_{2}(\mathbb{Q}_{p}))(\Lambda : \operatorname{Submodule}(\mathbb{Z}_{p}, \mathbb{Q}_{p}^{2})),\;\Lambda N=\{yN \mid y \in \Lambda\}\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.mulRight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In particular $\mathbb{Z}_{p}^{2}M$ consists of the integral combinations of the two rows of $M$.

**Definition 1.3 (The content of a matrix).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](M : \operatorname{Mat}_{2}(\mathbb{Q}_{p})),\\&\quad \operatorname{c}(M)=\operatorname{sup}\{c \in \mathbb{Z} \mid \forall (i, j : \{0, 1\}),\;\lvert M_{ij} \rvert \leq p^{-c}\}\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.matContent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

It is the exponent of the largest power of $p$ that divides all four entries. For the zero matrix the set is unbounded, and the supremum is zero by convention.

**Theorem 1.4 (The content is the least valuation).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](M : \operatorname{Mat}_{2}(\mathbb{Q}_{p})),\;M \neq 0 \Rightarrow\\&\quad \operatorname{c}(M)=\operatorname{min}\{\operatorname{v}(M_{ij}) \mid i, j \in \{0, 1\},\;M_{ij} \neq 0\}\\&\quad \land \forall (c : \mathbb{Z}),\;c \leq \operatorname{c}(M) \Leftrightarrow \forall (i, j : \{0, 1\}),\;\lvert M_{ij} \rvert \leq p^{-c}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/LatticeTree.isLeast_matContent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The minimum is attained at a nonzero entry. The second line restates the definition as an equivalence, which holds because the matrix is not zero.

**Definition 1.5 (Lattices in the plane).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))],\;\operatorname{Lat}_{p}=\{\Lambda : \operatorname{Submodule}(\mathbb{Z}_{p}, \mathbb{Q}_{p}^{2}) \mid \operatorname{FinitelyGenerated}(\Lambda) \land \operatorname{Span}_{\mathbb{Q}_{p}}(\Lambda)=\mathbb{Q}_{p}^{2}\}\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.PadicLattice` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

Over $\mathbb{Z}_{p}$ every such submodule has a basis of two vectors.

**Definition 1.6 (Lattices up to scaling).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\Lambda, \Gamma : \operatorname{Lat}_{p}),\;\Lambda \sim \Gamma \Leftrightarrow \exists (c : \mathbb{Q}_{p}),\;c \neq 0 \land \Gamma=c\Lambda\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.homothety` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

Two such lattices are called homothetic. This is an equivalence relation.

**Definition 1.7 (The vertices).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))],\;\operatorname{Vert}_{p}=\operatorname{Lat}_{p} / \sim\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.LatticeVertex` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

A vertex is a class $[\Lambda]$ of homothetic lattices.

**Definition 1.8 (The graph of lattice classes).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](v, w : \operatorname{Vert}_{p}),\;\operatorname{Adj}_{\operatorname{T}_{p}}(v, w) \Leftrightarrow\\&\quad \exists (\Lambda, \Gamma : \operatorname{Lat}_{p}),\;[\Lambda]=v \land [\Gamma]=w \land p\Lambda \subset \Gamma \land \Gamma \subset \Lambda\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.latticeGraph` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

Both inclusions are strict. The relation is symmetric, because $p\Gamma \subset p\Lambda \subset \Gamma$. The graph is written $\operatorname{T}_{p}$.

**Definition 1.9 (The vertex of a matrix).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](M : \operatorname{Mat}_{2}(\mathbb{Q}_{p})),\\&\quad (\operatorname{det}(M) \neq 0 \Rightarrow \operatorname{vert}(M)=[\mathbb{Z}_{p}^{2}M]) \land (\operatorname{det}(M)=0 \Rightarrow \operatorname{vert}(M)=[\mathbb{Z}_{p}^{2}])\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.vertexOf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An invertible matrix gives the class of the lattice spanned by its rows. Singular matrices receive an arbitrary value.

**Definition 1.10 (The root).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))],\;o_{p}=\operatorname{vert}(1)\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.rootVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The root is the class of the standard lattice.

**Definition 1.11 (Invertible matrices act on the graph).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](N : \operatorname{GL}_{2}(\mathbb{Q}_{p}))(\Lambda : \operatorname{Lat}_{p}),\;\operatorname{g}_{N}([\Lambda])=[\Lambda N]\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/LatticeTree.translate` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

Multiplication by $N$ preserves scaling and strict inclusion. So $\operatorname{g}_{N}$ is an automorphism of the graph, with inverse $\operatorname{g}_{N^{-1}}$.

**Theorem 1.12 (The lattice classes form a tree).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))],\;\operatorname{Tree}(\operatorname{T}_{p})\\&\land (\forall (v : \operatorname{Vert}_{p}),\;\exists (M : \operatorname{Mat}_{2}(\mathbb{Q}_{p})),\;\operatorname{det}(M) \neq 0 \land \operatorname{vert}(M)=v)\\&\land (\forall (M, N : \operatorname{Mat}_{2}(\mathbb{Q}_{p})),\;\operatorname{det}(M) \neq 0 \Rightarrow \operatorname{det}(N) \neq 0 \Rightarrow\\&\quad \operatorname{dist}_{\operatorname{T}_{p}}(\operatorname{vert}(M), \operatorname{vert}(N))=\operatorname{v}(\operatorname{det}(NM^{-1}))-2\operatorname{c}(NM^{-1}))\\&\land \forall (N : \operatorname{GL}_{2}(\mathbb{Q}_{p})),\\&\quad (\forall (M : \operatorname{Mat}_{2}(\mathbb{Q}_{p})),\;\operatorname{det}(M) \neq 0 \Rightarrow \operatorname{g}_{N}(\operatorname{vert}(M))=\operatorname{vert}(MN))\\&\quad \land (\forall (M : \operatorname{GL}_{2}(\mathbb{Q}_{p}))(v : \operatorname{Vert}_{p}),\;\operatorname{g}_{N}(\operatorname{g}_{M}(v))=\operatorname{g}_{MN}(v))\\&\quad \land (\forall (v, w : \operatorname{Vert}_{p}),\;\operatorname{dist}_{\operatorname{T}_{p}}(\operatorname{g}_{N}(v), \operatorname{g}_{N}(w))=\operatorname{dist}_{\operatorname{T}_{p}}(v, w))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/LatticeTree.isTree_latticeGraph` (`✓ std3`). ∎

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

This graph is the Bruhat–Tits tree of $\operatorname{GL}_{2}(\mathbb{Q}_{p})$. The first lines say that it is a tree and that every vertex comes from an invertible matrix. The last lines describe the action of invertible matrices, which is a right action and preserves distances.

The distance formula says how far two lattices are from each other. In suitable coordinates the matrix $NM^{-1}$ is diagonal with entries $p^{e}$ and $p^{f}$, where $e \leq f$. Then the determinant has valuation $e+f$, the content is $e$, and the distance is $f-e$.

For the proof consider the function that sends $\operatorname{vert}(M)$ to $\operatorname{v}(\operatorname{det}(M))-2\operatorname{c}(M)$. It does not change when $M$ is scaled, and it satisfies the conditions of a level function in `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.isLevel_iff`. So the graph is a tree and the function is the distance from the root. The action of $M^{-1}$ moves any vertex $\operatorname{vert}(M)$ to the root, which gives the general formula.

## References

- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.LatticeVertex`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.PadicLattice`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.homothety`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.isLeast_matContent`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.isTree_latticeGraph`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.latticeGraph`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.matContent`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.mulRight`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.rootVertex`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.stdLattice`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.translate`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/LatticeTree.vertexOf`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.isLevel_iff`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap](../../../Combinatorics/Graph/Distances/RootedTreeOverlap.md)
