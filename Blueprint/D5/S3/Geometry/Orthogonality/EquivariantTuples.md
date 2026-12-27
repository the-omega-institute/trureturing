# Maps of several vectors that commute with rotations

## Abstract

A map that assigns a vector to m independent vectors of an oriented Euclidean space of dimension m + 1 commutes with all rotations exactly when its value is a combination of the arguments and of their normal with coefficients that depend only on the inner products of the arguments. It then commutes with all isometries exactly when the coefficient of the normal is zero.

Take two vectors in three-space and form a third vector from them. If the recipe uses only the geometry of the space, then turning the two arguments turns the result in the same way. Sums and multiples have this property, and so has the cross product. A mirror tells them apart. A reflection carries $x+y$ to the sum of the mirror images, but it carries $x \times y$ to the negative of the cross product of the mirror images.

The theorems below say that this is the complete picture in every dimension. Let $E$ be a Euclidean space of dimension $m+1$ and let $x=(x_{1},...,x_{m})$ be linearly independent. A map that respects rotations returns a combination of $x_{1},...,x_{m}$ and of one further vector, the normal of the tuple. The coefficients are functions of the inner products of the arguments. The map respects reflections exactly when the normal does not occur.

A tuple is a function $x:\operatorname{Fin}(m) \to E$, where $\operatorname{Fin}(m)$ is a set with $m$ elements. The group of all linear isometries of $E$ onto itself is written $\operatorname{O}(E)$. Each of them has determinant $1$ or $-1$, and those of determinant $1$ are the rotations. For an isometry $Q$ the tuple $Q \circ x$ consists of the vectors $Q(x_{i})$. The Gram matrix $\operatorname{Gram}(x)$ has the entries $\langle x_{i},x_{j}\rangle$.

**Definition 1.1 (Determinant of an isometry).**

$$\begin{aligned}&\forall(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(Q:\operatorname{O}(E)),\;\operatorname{isoDet}(Q)=\operatorname{det}(Q)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/EquivariantTuples.isoDet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the usual determinant of $Q$ as a linear map. In the formulas below it is written $\operatorname{det}(Q)$.

**Definition 1.2 (The normal of a tuple).**

$$\begin{aligned}&\forall(m:\mathbb{N})(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(b:\operatorname{OrthonormalBasis}(\operatorname{Fin}(m+1),\mathbb{R},E))(x:\operatorname{Fin}(m) \to E),\\&\quad \operatorname{cross}_{b}(x)=\sum_{i \in \operatorname{Fin}(m+1)}\operatorname{det}_{b}(x,b_{i}) \cdot b_{i}\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/EquivariantTuples.cross` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{det}_{b}(x,v)$ is the determinant of the vectors $x_{1},...,x_{m},v$ in the coordinates given by the orthonormal basis $b$. The basis enters only through its orientation. In three-space with the standard basis, $\operatorname{cross}_{b}(x_{1},x_{2})$ is the cross product. In the plane it is the vector $x_{1}$ turned by a right angle.

**Theorem 1.3 (What the normal is).**

$$\begin{aligned}&\forall(m:\mathbb{N})(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(b:\operatorname{OrthonormalBasis}(\operatorname{Fin}(m+1),\mathbb{R},E))(x:\operatorname{Fin}(m) \to E),\\&\quad (\forall(v:E),\;\langle\operatorname{cross}_{b}(x),v\rangle=\operatorname{det}_{b}(x,v))\\&\quad \land \Vert\operatorname{cross}_{b}(x)\Vert^{2}=\operatorname{det}(\operatorname{Gram}(x))\\&\quad \land (\operatorname{cross}_{b}(x) \neq 0 \Leftrightarrow \operatorname{LinearIndependent}(\mathbb{R},x))\\&\quad \land \forall(Q:\operatorname{O}(E)),\;\operatorname{cross}_{b}(Q \circ x)=\operatorname{det}(Q) \cdot Q(\operatorname{cross}_{b}(x))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/EquivariantTuples.cross_characterization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Soledad Villar, David W. Hogg, Kate Storey-Fisher, Weichi Yao, and Ben Blum-Smith (2021). *Scalars are universal: Equivariant machine learning, structured like classical physics*. DOI: [10.48550/arXiv.2106.06610](https://doi.org/10.48550/arXiv.2106.06610). URL: <https://arxiv.org/abs/2106.06610>.

*Commentary.*

The first clause determines the normal. It is the vector whose inner product with $v$ is the signed volume of the box spanned by $x_{1},...,x_{m}$ and $v$. In particular the normal is orthogonal to all arguments. Its length is the volume of the box spanned by the arguments, so it is zero exactly when they are dependent.

The last clause contains the difference between rotations and reflections. A rotation carries the normal of $x$ to the normal of the image tuple. An isometry of determinant $-1$ carries it to the negative of that normal. This follows from the first clause, because an isometry multiplies every determinant by $\operatorname{det}(Q)$.

**Theorem 1.4 (Unique coefficients).**

$$\begin{aligned}&\forall(m:\mathbb{N})(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(b:\operatorname{OrthonormalBasis}(\operatorname{Fin}(m+1),\mathbb{R},E))(x:\operatorname{Fin}(m) \to E),\\&\quad \operatorname{LinearIndependent}(\mathbb{R},x) \Rightarrow \forall(v:E),\\&\quad \exists(c:\operatorname{Fin}(m) \to \mathbb{R})(\delta:\mathbb{R}),\\&\quad \quad v=\sum_{i \in \operatorname{Fin}(m)}c_{i}x_{i}+\delta \cdot \operatorname{cross}_{b}(x)\\&\quad \quad \land \Vert v\Vert^{2}=c \cdot \operatorname{Gram}(x)c+\delta^{2}\operatorname{det}(\operatorname{Gram}(x))\\&\quad \quad \land \forall(c':\operatorname{Fin}(m) \to \mathbb{R})(\delta':\mathbb{R}),\\&\quad \quad \quad v=\sum_{i \in \operatorname{Fin}(m)}c'_{i}x_{i}+\delta' \cdot \operatorname{cross}_{b}(x) \Rightarrow c'=c \land \delta'=\delta\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/EquivariantTuples.exists_unique_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The $m$ independent vectors and their normal are $m+1$ independent vectors in a space of dimension $m+1$, so they form a basis. The normal is orthogonal to the arguments, and this gives the formula for the length. Here $c \cdot \operatorname{Gram}(x)c$ is the number $\sum_{i,j}c_{i}\langle x_{i},x_{j}\rangle c_{j}$.

A map with values on the unit sphere therefore satisfies one equation, $c \cdot \operatorname{Gram}(x)c+\delta^{2}\operatorname{det}(\operatorname{Gram}(x))=1$. For three unit vectors in four-space the four coefficients are bound by this equation and by nothing else.

**Theorem 1.5 (Maps that commute with rotations).**

$$\begin{aligned}&\forall(m:\mathbb{N})(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(b:\operatorname{OrthonormalBasis}(\operatorname{Fin}(m+1),\mathbb{R},E)),\\&\quad \forall(X:\operatorname{Set}(\operatorname{Fin}(m) \to E))(G:(\operatorname{Fin}(m) \to E) \to E),\\&\quad (\forall x \in X,\;\operatorname{LinearIndependent}(\mathbb{R},x)) \Rightarrow\\&\quad ((\forall(Q:\operatorname{O}(E)),\;\operatorname{det}(Q)=1 \Rightarrow \forall x \in X,\;Q \circ x \in X \Rightarrow G(Q \circ x)=Q(G(x)))\\&\quad \quad \Leftrightarrow \exists(c:\operatorname{Matrix}(\operatorname{Fin}(m),\operatorname{Fin}(m),\mathbb{R}) \to \operatorname{Fin}(m) \to \mathbb{R})(\delta:\operatorname{Matrix}(\operatorname{Fin}(m),\operatorname{Fin}(m),\mathbb{R}) \to \mathbb{R}),\\&\quad \quad \quad \forall x \in X,\;G(x)=\sum_{i \in \operatorname{Fin}(m)}c_{i}(\operatorname{Gram}(x))x_{i}+\delta(\operatorname{Gram}(x)) \cdot \operatorname{cross}_{b}(x))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/EquivariantTuples.rotation_equivariant_iff` (`✓ std3`). ∎

*Citation.* Soledad Villar, David W. Hogg, Kate Storey-Fisher, Weichi Yao, and Ben Blum-Smith (2021). *Scalars are universal: Equivariant machine learning, structured like classical physics*. DOI: [10.48550/arXiv.2106.06610](https://doi.org/10.48550/arXiv.2106.06610). URL: <https://arxiv.org/abs/2106.06610>.

*Commentary.*

The set $X$ contains the tuples on which the map is considered. It can be the set of all independent tuples, or the set of all independent tuples of unit vectors, or any part of them, for example the tuples in an open set. The equation is asked for only when both $x$ and $Q \circ x$ are in $X$. If $X$ is stable under rotations, this says that $G$ commutes with all rotations. The map $G$ is arbitrary outside $X$, and no continuity is assumed.

Two independent tuples with the same Gram matrix differ by an isometry. In dimension $m+1$ this isometry can be chosen to be a rotation, since a reflection in the hyperplane spanned by the arguments does not move them. So a map that commutes with rotations is determined on all tuples of $X$ with a given Gram matrix by one value, and its coefficients are the same for all of them. Conversely, every choice of the functions $c$ and $\delta$ gives a map that commutes with rotations.

For maps defined on all tuples this is a known consequence of the invariant theory of the orthogonal group.

**Theorem 1.6 (A mirror sees one coefficient).**

$$\begin{aligned}&\forall(m:\mathbb{N})(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(b:\operatorname{OrthonormalBasis}(\operatorname{Fin}(m+1),\mathbb{R},E))(x:\operatorname{Fin}(m) \to E),\\&\quad \operatorname{LinearIndependent}(\mathbb{R},x) \Rightarrow \forall(G:(\operatorname{Fin}(m) \to E) \to E),\\&\quad (\forall(Q:\operatorname{O}(E)),\;\operatorname{det}(Q)=1 \Rightarrow G(Q \circ x)=Q(G(x))) \Rightarrow\\&\quad \forall(c:\operatorname{Fin}(m) \to \mathbb{R})(\delta:\mathbb{R}),\;G(x)=\sum_{i \in \operatorname{Fin}(m)}c_{i}x_{i}+\delta \cdot \operatorname{cross}_{b}(x) \Rightarrow\\&\quad (\forall(Q:\operatorname{O}(E)),\;G(Q \circ x)=Q(\sum_{i \in \operatorname{Fin}(m)}c_{i}x_{i}+\operatorname{det}(Q)\delta \cdot \operatorname{cross}_{b}(x)))\\&\quad \land ((\forall(Q:\operatorname{O}(E)),\;G(Q \circ x)=Q(G(x)))\\&\quad \quad \Leftrightarrow (\exists(Q:\operatorname{O}(E)),\;\operatorname{det}(Q)=-1 \land G(Q \circ x)=Q(G(x)))\\&\quad \quad \Leftrightarrow \delta=0\\&\quad \quad \Leftrightarrow G(x) \in \operatorname{span}(\mathbb{R},\{x_{i} \mid i \in \operatorname{Fin}(m)\}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/EquivariantTuples.isometry_equivariant_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Soledad Villar, David W. Hogg, Kate Storey-Fisher, Weichi Yao, and Ben Blum-Smith (2021). *Scalars are universal: Equivariant machine learning, structured like classical physics*. DOI: [10.48550/arXiv.2106.06610](https://doi.org/10.48550/arXiv.2106.06610). URL: <https://arxiv.org/abs/2106.06610>.

*Commentary.*

The hypothesis concerns a single tuple $x$ and its images under isometries. The first conclusion compares the value at the image tuple with the image of the value. The coefficients of the arguments are the same. The coefficient of the normal is multiplied by $\operatorname{det}(Q)$.

The second conclusion states that four conditions are equivalent. It is enough to test one reflection. If the map commutes with it at $x$, then the coefficient of the normal is zero and the map commutes at $x$ with every isometry. For example, the map $(x,y) \mapsto x \times y$ in three-space has the coefficients $0,0,1$, and it commutes with no reflection at any independent pair.

**Theorem 1.7 (Few arguments see no orientation).**

$$\begin{aligned}&\forall(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(I:\operatorname{Type})(x:I \to E),\;\operatorname{dim}(\operatorname{span}(\mathbb{R},\{x_{i} \mid i \in I\}))+2 \leq \operatorname{dim}(E) \Rightarrow\\&\forall(G:(I \to E) \to E),\;(\forall(Q:\operatorname{O}(E)),\;\operatorname{det}(Q)=1 \Rightarrow G(Q \circ x)=Q(G(x))) \Rightarrow\\&\quad G(x) \in \operatorname{span}(\mathbb{R},\{x_{i} \mid i \in I\}) \land \forall(Q:\operatorname{O}(E)),\;G(Q \circ x)=Q(G(x))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/EquivariantTuples.isometry_equivariant_of_finrank_span` (`✓ std3`). ∎

*Citation.* Soledad Villar, David W. Hogg, Kate Storey-Fisher, Weichi Yao, and Ben Blum-Smith (2021). *Scalars are universal: Equivariant machine learning, structured like classical physics*. DOI: [10.48550/arXiv.2106.06610](https://doi.org/10.48550/arXiv.2106.06610). URL: <https://arxiv.org/abs/2106.06610>.

*Commentary.*

If the arguments leave at least two dimensions free, then there is no distinguished normal. The reflections in hyperplanes that contain the arguments fix every argument. A product of two of them is a rotation that fixes the arguments, so it fixes $G(x)$. Every vector outside the span is moved by at least one of these rotations. The value is therefore in the span, and the map commutes with all isometries at $x$. The dimension is that of a finite-dimensional space. It is counted as zero for a space of infinite dimension, which the hypothesis excludes.

This covers every dependent tuple of $m$ vectors in dimension $m+1$, and every tuple of fewer than $m$ vectors. So a map that distinguishes a space from its mirror image needs at least as many independent arguments as the dimension minus one. In four-space these are three independent vectors. For maps defined on all tuples the argument is known. Here only the values at one tuple and its images are used.

## References

- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.cross`
- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.cross_characterization`
- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.exists_unique_coefficients`
- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.isoDet`
- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.isometry_equivariant_of_finrank_span`
- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.isometry_equivariant_tfae`
- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.rotation_equivariant_iff`
