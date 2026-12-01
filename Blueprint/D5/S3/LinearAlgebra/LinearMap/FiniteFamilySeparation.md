# Separating a finite family of orthogonal operators

## Abstract

A single orthonormal pair tests equality of indices in a finite family of real orthogonal operators on an inner product space of algebraic dimension at least two precisely when operators at distinct indices are never equal up to sign.

Let E be a real inner product space of algebraic dimension at least two. Let I be a finite index type and take a family A of linear isometric equivalences from E onto itself, indexed by I. For two inputs u,v, compare the absolute inner product of A(i)u and A(j)v for each ordered pair of indices.

**Theorem 1.1 (A common orthonormal pair for every comparison).**

$$\forall E \in \mathit{RealInnerProductSpaces},\; 2 \le \operatorname{rank}\left(E\right) \Rightarrow \left(\forall I \in \mathit{FiniteIndexTypes},\; \forall A \in \operatorname{LinearIsometricEquivalenceFamilies}\left(I, E\right),\; \left(\exists u \in E,\; \exists v \in E,\; \left(\left\lVert u \right\rVert = 1 \land \left(\left\lVert v \right\rVert = 1 \land \operatorname{inner}\left(u, v\right) = 0\right)\right) \land \left(\forall i \in I,\; \forall j \in I,\; \left|\operatorname{inner}\left(\operatorname{A}\left(i, u\right), \operatorname{A}\left(j, v\right)\right)\right| = 0 \Leftrightarrow i = j\right)\right) \Leftrightarrow \left(\forall i \in I,\; \forall j \in I,\; i \ne j \Rightarrow \left(\left(\exists x \in E,\; \operatorname{A}\left(i, x\right) \ne \operatorname{A}\left(j, x\right)\right) \land \left(\exists x \in E,\; \operatorname{A}\left(i, x\right) \ne -\operatorname{A}\left(j, x\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/LinearMap/FiniteFamilySeparation.orthonormal_separation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single ordered orthonormal pair u,v detects equality of all indices by a zero absolute inner product of A(i)u and A(j)v exactly when each pair of distinct indices gives operators that differ both from each other and from each other's negative. The two witnesses x on the right may be different.

If the operators differ up to sign, their two coincidence subspaces at each distinct index pair are proper. Over the infinite field of real numbers, a finite union of proper subspaces leaves a nonzero vector u outside all of them. For every unequal i,j, the vector q=A(j)⁻¹A(i)u lies outside the line through u. Indeed, q and u have the same norm, so a real scalar relating them would have to be +1 or −1.

The line of u is finite-dimensional and equals its double orthogonal complement. Since the ambient dimension is at least two, the orthogonal complement of u contains a nonzero vector, including when the ambient space is infinite-dimensional or incomplete. For each unequal i,j its intersection with the orthogonal complement of q is proper, since otherwise q would belong to the orthogonal complement of u⊥, which is the line through u. Choose a nonzero v in the orthogonal complement of u outside the union of these intersections. Each unequal pair gives a nonzero cross inner product, while a common isometry preserves the zero inner product. Normalizing u and v preserves the zero test.

Conversely, for distinct indices the cross inner product is nonzero. Agreement of the two operators on u, either with the same sign or with opposite signs, would force this inner product to vanish by isometry and orthogonality. This proves both required distinctions. Empty and singleton index types also satisfy the criterion.

The assumptions limit the test in concrete ways. In dimension one even a singleton has no orthonormal input pair. For a countable family on the real inner product space of finitely supported sequences, take the identity and the sign change at each single coordinate. These maps are pairwise distinct up to sign. For every first input u there is a coordinate outside its support. The corresponding sign change fixes u, so its cross reading against the identity vanishes for every v orthogonal to u.

A complex scalar can preserve the norm at phases other than the two real signs. The identity and multiplication by i are distinct up to sign, yet the cross reading vanishes on every orthonormal pair. Surjectivity also matters. On real finitely supported sequences, embed one copy into the even coordinates and another into the odd coordinates. The two embeddings differ up to sign and their ranges are orthogonal, so every cross reading is zero.

For a fixed finite family with an unequal pair, a separating frame gives a positive minimum of the finitely many absolute off-diagonal readings. Its value depends on the family. On the real plane, compare the identity with rotation by a nonzero angle θ close to zero. Every orthonormal frame gives absolute cross reading |sin θ|, which tends to zero with θ. A numerical lower bound for a concrete family therefore needs its own calibration.

## References

- Truth anchor: `D5/S3/LinearAlgebra/LinearMap/FiniteFamilySeparation.orthonormal_separation_iff`
