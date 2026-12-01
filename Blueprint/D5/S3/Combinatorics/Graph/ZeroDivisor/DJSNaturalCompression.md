# Natural zero-product compression of finite rings

## Abstract

Natural zero-product compression on finite unital rings refines association by units on both sides.

**Theorem 1.1 (Question 2.4 on all finite unital rings).**

$$\forall (C: \operatorname{FiniteZeroProductCompression}) (A: \operatorname{Type}) [\operatorname{Ring}\left(A\right)] [\operatorname{Finite}\left(A\right)] (a, b: A), \operatorname{rel}\left(C, A, a, b\right) \to \exists u, v: \operatorname{Units}\left(A\right), a = b \cdot u \land a = v \cdot b$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent` (`✓ std3`). ∎

*Resolves.* `Problems/duric-jevdenic-stopar-question-24` (proved) by `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"duric-jevdenic-stopar-question-24","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alen Đurić, Sara Jevđenić, and Nik Stopar (2018). *Compressed zero-divisor graphs of noncommutative rings*. DOI: [10.48550/arXiv.1810.02776](https://doi.org/10.48550/arXiv.1810.02776). URL: <https://arxiv.org/pdf/1810.02776v1#page=5>.

*Commentary.*

Let C assign a setoid to every finite unital ring. The relation is preserved by every unital ring homomorphism between finite rings. Replacing both factors by equivalent representatives preserves whether their ordered product is zero. These two conditions give the functor of Proposition 2.3. Its vertices are classes, a directed edge is exactly a zero product of representatives, and a morphism acts on representatives by the ring homomorphism. The adjacency rule includes loops. Conversely, the exact adjacency rule and the representative formula for maps recover the two conditions on C.

If a point lies outside an additive subgroup of a finite abelian group, a cyclic coordinate of the quotient detects the point. A preimage of the coordinate generator supplies an element of the same cyclic order in the original group. Composing the coordinate projection with this cyclic embedding gives an additive endomorphism that vanishes on the subgroup and detects the point.

The left regular representation into the finite additive endomorphism ring compares endomorphisms vanishing on the principal right ideals. The right regular representation into the opposite ring compares those vanishing on the principal left ideals. The additive separation argument gives equality of each pair of ideals. Proposition 2.2 and its opposite-ring version give the passage from ideal equality to unit association. Here an idempotent power of a multiplier and its complementary idempotent give the unit explicitly, using both ideal equalities. The proof also applies to the zero ring.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent`
