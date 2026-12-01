# Natural zero-product compression of finite rings

## Abstract

Natural zero-product compression on finite unital rings refines association by units on both sides.

**Definition 1.1 (Finite zero-product compression).**

$$\operatorname{FiniteZeroProductCompression}.\{u\} : \operatorname{Type} (u + 1)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.FiniteZeroProductCompression` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alen Đurić, Sara Jevđenić, and Nik Stopar (2018). *Compressed zero-divisor graphs of noncommutative rings*. DOI: [10.48550/arXiv.1810.02776](https://doi.org/10.48550/arXiv.1810.02776). URL: <https://arxiv.org/pdf/1810.02776v1#page=5>.

*Commentary.*

A compression assigns a setoid to every finite unital ring in a fixed universe, including the zero ring. Every unital ring homomorphism between such rings preserves the equivalence. Replacing either or both factors by equivalent representatives preserves whether their ordered product is zero.

**Definition 1.2 (Quotient digraph functor).**

$$\operatorname{QuotientDigraphFunctor}.\{u\} : (\forall (R : \operatorname{Type} u) [\operatorname{Ring} R] [\operatorname{Finite} R], \operatorname{Setoid} R) \to \operatorname{Type} (u + 1)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.QuotientDigraphFunctor` (`✓ std3`).

*Citation.* Alen Đurić, Sara Jevđenić, and Nik Stopar (2018). *Compressed zero-divisor graphs of noncommutative rings*. DOI: [10.48550/arXiv.1810.02776](https://doi.org/10.48550/arXiv.1810.02776). URL: <https://arxiv.org/pdf/1810.02776v1#page=5>.

*Commentary.*

Given a family of setoids on the finite unital rings in a fixed universe, the functor of Proposition 2.3 has the quotient classes as vertices. An edge from the class of a to the class of b exists exactly when the ordered product ab is zero, including when the two classes coincide. Each unital ring homomorphism sends the class of a to the class of its image. These vertex maps preserve edges and respect identity and composition.

**Definition 1.3 (Compression induced by the quotient digraph functor).**

$$\operatorname{toCompression}.\{u\} : \forall \{rel : \forall (R : \operatorname{Type} u) [\operatorname{Ring} R] [\operatorname{Finite} R], \operatorname{Setoid} R\}, \operatorname{QuotientDigraphFunctor}.\{u\}(rel) \to \operatorname{FiniteZeroProductCompression}.\{u\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.toCompression` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alen Đurić, Sara Jevđenić, and Nik Stopar (2018). *Compressed zero-divisor graphs of noncommutative rings*. DOI: [10.48550/arXiv.1810.02776](https://doi.org/10.48550/arXiv.1810.02776). URL: <https://arxiv.org/pdf/1810.02776v1#page=5>.

*Commentary.*

The construction keeps the given family of setoids. A vertex map carries equal classes to equal classes, and its formula on representatives gives preservation of the equivalence by the underlying ring homomorphism. Equal classes in each factor give the same ordered adjacency, and the exact zero-product rule then gives the required equivalence of zero products.

**Theorem 1.4 (Question 2.4 on all finite unital rings).**

$$\forall (C: \operatorname{FiniteZeroProductCompression}.\{u\}) \{A: \operatorname{Type} u\} [\operatorname{Ring}\left(A\right)] [\operatorname{Finite}\left(A\right)] \{a, b: A\}, \operatorname{rel}\left(C, A, a, b\right) \to \exists U, V: \operatorname{Units}\left(A\right), a = b \cdot (U : A) \land a = (V : A) \cdot b$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent` (`✓ std3`). ∎

*Resolves.* `Problems/duric-jevdenic-stopar-question-24` (proved) by `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"duric-jevdenic-stopar-question-24","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alen Đurić, Sara Jevđenić, and Nik Stopar (2018). *Compressed zero-divisor graphs of noncommutative rings*. DOI: [10.48550/arXiv.1810.02776](https://doi.org/10.48550/arXiv.1810.02776). URL: <https://arxiv.org/pdf/1810.02776v1#page=5>.

*Commentary.*

Question 2.4 asks, “Does the conclusion of Proposition 2.3 hold for any finite unital ring A?” The functor in that proposition induces a compression by the construction above. Equal quotient classes imply equivalent representatives, so the theorem gives a right unit and a left unit relating them in any finite unital ring.

If a point lies outside an additive subgroup of a finite abelian group, a cyclic coordinate of the quotient detects the point. A suitable multiple of a preimage of the coordinate generator has the same cyclic order in the original group. Composing the coordinate projection with this cyclic embedding gives an additive endomorphism that vanishes on the subgroup and detects the point.

The left regular representation into the finite additive endomorphism ring compares endomorphisms vanishing on the principal right ideals. The right regular representation into the opposite ring compares those vanishing on the principal left ideals. The additive separation argument gives equality of each pair of ideals. Proposition 2.2 and its opposite-ring version give the passage from ideal equality to unit association. Here an idempotent power of a multiplier and its complementary idempotent give the unit explicitly, using both ideal equalities. The proof also applies to the zero ring.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.FiniteZeroProductCompression`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.QuotientDigraphFunctor`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.toCompression`
