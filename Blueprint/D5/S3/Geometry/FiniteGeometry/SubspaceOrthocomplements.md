# Orthocomplements of finite subspace lattices

## Abstract

Over a finite division ring, the lattice of subspaces has an orthocomplement exactly in dimension at most one, and in dimension two when the number of scalars is odd.

Throughout, K is a division ring with finitely many elements and V is a left vector space over K. Sub(K,V) is the set of subspaces of V ordered by inclusion, dim is the dimension as a cardinal, and finrank is the dimension as a natural number. A one-dimensional subspace U is called self-orthogonal for a map perp of Sub(K,V) to itself when U is contained in perp(U).

**Theorem 1.1 (Self-orthogonal lines in dimension three).**

$$\begin{aligned}&\forall (K V:Type) [\operatorname{DivisionRing}\left(K\right)] [\operatorname{Finite}\left(K\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)],\\&\operatorname{finrank}\left(K, V\right)=3\implies \forall perp:\operatorname{Sub}\left(K, V\right)\to \operatorname{Sub}\left(K, V\right), \operatorname{Antitone}\left(perp\right) \land \operatorname{Involutive}\left(perp\right)\implies\\&(\neg \operatorname{IsSquare}\left(\operatorname{card}\left(K\right)\right)\implies \operatorname{card}\left(\{U:\operatorname{Sub}\left(K, V\right)\mid \operatorname{finrank}\left(K, U\right)=1 \land U\leq \operatorname{perp}\left(U\right)\}\right)=\operatorname{card}\left(K\right)+1) \land\\&\forall s:\mathbb{N}, \operatorname{card}\left(K\right)=s^2\implies \exists k:\mathbb{N},\\&\quad \operatorname{card}\left(\{U:\operatorname{Sub}\left(K, V\right)\mid \operatorname{finrank}\left(K, U\right)=1 \land U\leq \operatorname{perp}\left(U\right)\}\right)=s^2+1+2ks \land 2k+s\leq s^2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.self_orthogonal_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The one-dimensional and two-dimensional subspaces of a three-dimensional space are the points and lines of a projective plane, whose order is the number of elements of K because a two-dimensional space has |K|+1 one-dimensional subspaces. An order-reversing involution exchanges the least and the greatest subspace and carries atoms to coatoms, so it sends one-dimensional subspaces to two-dimensional ones. If p is contained in perp(q) then q is contained in perp(p). The count of absolute points of a polarity applies.

**Theorem 1.2 (A self-orthogonal line in every dimension above two).**

$$\begin{aligned}&\forall (K V:Type) [\operatorname{DivisionRing}\left(K\right)] [\operatorname{Finite}\left(K\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)],\\&2<\operatorname{dim}\left(K, V\right)\implies \forall perp:\operatorname{Sub}\left(K, V\right)\to \operatorname{Sub}\left(K, V\right), \operatorname{Antitone}\left(perp\right) \land \operatorname{Involutive}\left(perp\right)\implies\\&\exists U:\operatorname{Sub}\left(K, V\right), \operatorname{finrank}\left(K, U\right)=1 \land U\leq \operatorname{perp}\left(U\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.exists_self_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose there is no self-orthogonal line. A nonzero vector in the intersection of U and perp(U) would span one, so this intersection is zero for every U. Choose a three-dimensional subspace W and send a subspace U of W to the intersection of perp(U) with W. This reverses order. Applying it twice gives the intersection of U + perp(W) with W, which by the modular law is U + (perp(W) intersected with W) = U. The three-dimensional case then supplies a self-orthogonal line inside W, a contradiction.

Two hypotheses are shown to be needed by examples checked in the Lean source. Over the real numbers the Euclidean orthocomplement of a three-dimensional space has no self-orthogonal line. Sending the zero subspace to V and every other subspace to zero satisfies U <= perp(W) if and only if W <= perp(U), and has no self-orthogonal line, so being an involution cannot be weakened to this symmetry. The bound on the dimension is sharp by the next theorem.

**Theorem 1.3 (When an orthocomplement exists).**

$$\begin{aligned}&\forall (K V:Type) [\operatorname{DivisionRing}\left(K\right)] [\operatorname{Finite}\left(K\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)],\\&(\exists perp:\operatorname{Sub}\left(K, V\right)\to \operatorname{Sub}\left(K, V\right), \operatorname{Antitone}\left(perp\right) \land \operatorname{Involutive}\left(perp\right) \land \forall U:\operatorname{Sub}\left(K, V\right), \operatorname{IsCompl}\left(U, \operatorname{perp}\left(U\right)\right))\\&\iff \operatorname{dim}\left(K, V\right)\leq 1 \lor (\operatorname{dim}\left(K, V\right)=2 \land \operatorname{Odd}\left(\operatorname{card}\left(K\right)\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.exists_orthocomplement_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here IsCompl(U,W) says that U and W intersect in zero and together span V. In dimension above two a self-orthogonal line U would lie in the intersection of U and perp(U), which is zero. In dimension two an orthocomplement restricts to an involution without fixed points on the |K|+1 one-dimensional subspaces, so |K|+1 is even.

Conversely, in dimension at most two any two distinct proper nonzero subspaces are complementary lines. If their number is even, pair them off and exchange each pair, and exchange zero with V. In dimension at most one there are none, and in dimension two there are |K|+1. In particular, in characteristic two no space of dimension at least two has an orthocomplement.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.exists_orthocomplement_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.exists_self_orthogonal`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.self_orthogonal_count`
- Dependency: [D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints](PolarityAbsolutePoints.md)
