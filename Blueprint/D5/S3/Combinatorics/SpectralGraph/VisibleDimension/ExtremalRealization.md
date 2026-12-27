# Extremal Matrices with a Prescribed Symmetry Group

## Abstract

Every group of type A or B with an abelian group of odd order is the automorphism group of an extremal matrix, and a transitive permutation group preserves an extremal matrix exactly when it embeds in one of these groups.

A real symmetric matrix on 2^r m points, m odd, with a transitive symmetry group is extremal if every vertex sees 2^r (m+1)/2 dimensions, the largest possible number. Its automorphism group is of type A or of type B. This section shows that all groups of both types occur, and that they describe all transitive groups that preserve an extremal matrix.

Type A consists of the maps that send (u,e) to (a + u, b + e) or to (a - u, b + e), where u and a are in an abelian group A and e and b are vectors of bits. In type B the sign is determined by the first bit of b.

The matrices are found in two steps. Fourier inversion on A x F_2^r gives a translation-invariant matrix with as many different eigenvalues as possible. Its symmetry group may be larger than wanted. A small multiple of a second invariant matrix is then added. It separates the entries that the first one confuses, and it is so small that no visible dimension is lost.

**Theorem 1.1 (Every group of type A or B is an automorphism group).**

$$\begin{aligned}&\forall(A:\operatorname{Type})[\operatorname{AddCommGroup}\left(A\right)][\operatorname{Fintype}\left(A\right)][\operatorname{DecidableEq}\left(A\right)],\;\lvert A\rvert \text{ is odd } \Rightarrow\\&\quad (\forall r \in \mathbb{N},\;\exists K \in \mathbb{R}^{(A\times \mathbb{F}_{2}^{r})\times(A\times \mathbb{F}_{2}^{r})},\;(\forall x,y,\;K(x,y)=K(y,x))\\&\quad \quad \land \operatorname{Aut}\left(K\right)=\operatorname{typeA}\left(A, r\right) \land(\forall x,\;2\cdot v_{x}(K)=2^{r}\cdot(\lvert A\rvert+1)))\\&\quad \land(\forall s \in \mathbb{N},\;\exists K \in \mathbb{R}^{(A\times \mathbb{F}_{2}^{s+1})\times(A\times \mathbb{F}_{2}^{s+1})},\;(\forall x,y,\;K(x,y)=K(y,x))\\&\quad \quad \land \operatorname{Aut}\left(K\right)=\operatorname{typeB}\left(A, s\right) \land(\forall x,\;2\cdot v_{x}(K)=2^{s+1}\cdot(\lvert A\rvert+1)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization.exists_extremal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variables x and y run over the points of the respective matrix, and Aut(K) is the group of all permutations that preserve K. The theorem gives equality with this group, not only a group contained in it.

Linear independence of the vectors delta_x, K delta_x, K^2 delta_x and so on survives small changes of K, so the visible dimension cannot drop under a small perturbation. It cannot grow either, because it already has the largest value. For type B the added matrix is invariant under the multiplications of the generalised dihedral group from one side only, which removes the independent sign change of type A.

The order of A has to be odd. For the group with two elements and r = 0 the condition would read 2 v = 3. This example was checked by hand and is not compiled in Lean.

**Theorem 1.2 (Which transitive groups preserve an extremal matrix).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](G:\operatorname{Subgroup}\left(\operatorname{Sym}\left(X\right)\right))(r,m:\mathbb{N}),\\&\quad (G\text{ acts transitively on }X)\land m\text{ is odd } \land \lvert X\rvert=2^{r}\cdot m \Rightarrow\\&\quad ((\exists K \in \mathbb{R}^{X\times X},\;(\forall x,y \in X,\;K(x,y)=K(y,x))\land G\subseteq \operatorname{Aut}\left(K\right) \land(\forall x \in X,\;2\cdot v_{x}(K)=2^{r}\cdot(m+1)))\\&\quad \Leftrightarrow \exists A,\;A\text{ is an abelian group } \land \lvert A\rvert=m\\&\quad \quad \land((\exists e:X\to A\times \mathbb{F}_{2}^{r},\;e\text{ is bijective } \land(\forall \sigma \in G,\;e\circ \sigma \circ e^{-1} \in \operatorname{typeA}\left(A, r\right)))\\&\quad \quad \lor(\exists s \in \mathbb{N},\;r=s+1\land \exists e:X\to A\times \mathbb{F}_{2}^{s+1},\;e\text{ is bijective } \land(\forall \sigma \in G,\;e\circ \sigma \circ e^{-1} \in \operatorname{typeB}\left(A, s\right)))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization.admits_extremal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

So a transitive group preserves an extremal matrix exactly when some labelling of the points turns it into a subgroup of type A or of type B. The labels do not have to respect any structure on X other than this.

Not every transitive group has this property. The maps that send x to a x + b on Z/5 with a not zero form a transitive group with 20 elements. The groups for m = 5 and r = 0 have 10 elements, so no invariant symmetric matrix lets a vertex see 3 dimensions. In fact all entries off the diagonal are then equal.

Transitivity and oddness are needed. Let a permutation of order three move the points 1, 2 and 3 of five points in a cycle, and let K have the entries K(i,4) = K(4,i) = K(i,5) = K(5,i) = 1 for i at most 3, K(4,5) = K(5,4) = 1, K(5,5) = 2 and zeros elsewhere. This matrix is invariant and every point sees 3 dimensions, but a group of type A on five points has 10 elements and hence no element of order three. The cycle of length four is preserved by 8 permutations, and its vertices see 3 dimensions, the value of the formula for r = 1 and m = 2, but the groups of both types then have 4 elements. These examples were checked by hand and are not compiled in Lean.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization.admits_extremal_iff`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization.exists_extremal`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalActions](ExtremalActions.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification](ExtremalClassification.md)
