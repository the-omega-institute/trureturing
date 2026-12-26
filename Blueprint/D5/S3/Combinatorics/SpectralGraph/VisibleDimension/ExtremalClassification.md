# Symmetry Groups of Extremal Matrices

## Abstract

If the automorphism group of a real symmetric matrix is transitive on 2^r m points, with m odd, and a vertex sees the largest possible number of dimensions, the automorphism group belongs to one of two explicit families.

Let K be a real symmetric matrix with rows and columns indexed by a finite set X with 2^r m elements, m odd. If the group Aut(K) of permutations that preserve K is transitive, no vertex sees more than 2^r (m+1)/2 dimensions. The matrix is called extremal if this value is reached. This section answers which symmetry groups extremal matrices have.

There are two families. Both act on the points (u,e) with u in an abelian group A of order m and e a vector of bits. A group of type A consists of the maps that send (u,e) to (a + u, b + e) or to (a - u, b + e), with all a, b and both signs. In a group of type B the sign is tied to the first bit of b. Type B is a generalised dihedral group times a group of bit vectors, acting on itself by multiplication.

For three points the only possibility is type A with A of order three and no bits, which is the group of all six permutations. Indeed a symmetric matrix on three points with a transitive symmetry group has equal diagonal entries and equal off-diagonal entries.

**Theorem 1.1 (Classification of the symmetry groups).**

$$\begin{aligned}&\forall(X:\operatorname{Type})[\operatorname{Fintype}\left(X\right)][\operatorname{DecidableEq}\left(X\right)](K:\mathbb{R}^{X\times X})(r,m:\mathbb{N})(x:X),\;(\forall x,y \in X,\;K(x,y)=K(y,x))\land(\operatorname{Aut}\left(K\right)\text{ acts transitively on }X)\\&\quad \land m\text{ is odd } \land \lvert X\rvert=2^{r}\cdot m \land 2\cdot v_{x}(K)=2^{r}\cdot(m+1)\Rightarrow\\&\quad \exists A,\;A\text{ is an abelian group } \land \lvert A\rvert=m\\&\quad \quad \land(\operatorname{PermIso}\left(\operatorname{Aut}\left(K\right), \operatorname{typeA}\left(A, r\right)\right) \lor(\exists s \in \mathbb{N},\;r=s+1\land \operatorname{PermIso}\left(\operatorname{Aut}\left(K\right), \operatorname{typeB}\left(A, s\right)\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification.extremal_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PermIso means that a relabelling of the points turns one permutation group into the other. For m = 1 both types are the group of translations of F_2^r. For m at least three they are different, with 2^(r+1) m and 2^r m elements.

Equality in the bound means that K has 2^r simple eigenvalues and that all others are double. Every automorphism therefore acts on each eigenspace, a line or a plane, as a rotation or a reflection. The automorphisms that act on all of them with determinant one form an abelian group of order m, and this is A. The simple eigenvalues produce 2^r homomorphisms from Aut(K) to {1,-1}, and on every orbit of their common kernel exactly one element of A moves a given point to a given point.

Every automorphism commutes with all elements of A or inverts all of them. If the automorphisms that commute with A already act transitively, Aut(K) is of type A. Otherwise they form a subgroup of index two, and Aut(K) is of type B.

None of the assumptions can be left out. The cycle of length four has r = 1 and m = 2, its vertices see 3 dimensions, which is the value of the formula, and its automorphism group has 8 elements, while both types with two elements in A have 4. In the path with three vertices the middle vertex sees 2 dimensions, the largest value for m = 3, but Aut(K) has only 2 elements and is not transitive. The function k(z) = sin(2 pi z/5) + sin(4 pi z/5) on Z/5 gives a matrix k(y - x) that is not symmetric. Its vertices see 3 dimensions, and its automorphism group consists of the five rotations alone. These examples were checked by hand and are not compiled in Lean.

The conclusion does not characterise extremal matrices. The zero matrix on three points has all six permutations as automorphisms, a group of type A, and each vertex sees one dimension.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalClassification.extremal_classification`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalActions](ExtremalActions.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters](SignCharacters.md)
