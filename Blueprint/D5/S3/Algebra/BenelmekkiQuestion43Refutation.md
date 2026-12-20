# Benelmekki–Boulayat–Tamoussit Question 4.3

## Abstract

A nonzero nonunit in a Puiseux algebra over the field with seven elements is exponent-primitive and atomic, with unbounded lengths of nonunit products.

**Definition 1.1 (Exponent-primitivity).**

$$\operatorname{ExponentPrimitive}\left(f\right) \Leftrightarrow (\forall d \in M,\; (\forall s \in \operatorname{supp}\left(f\right),\; \exists t \in M,\; s = d + t) \Rightarrow \operatorname{AddUnit}\left(d\right))$$

*Formalization.* `D5/S3/Algebra/BenelmekkiQuestion43Refutation.ExponentPrimitive` (`✓ std3`).

*Citation.* Mohamed Benelmekki, Brahim Boulayat, and Ali Tamoussit (2026). *On the Atomicity of Exponential Puiseux Algebras*. DOI: [10.48550/arXiv.2612.21246](https://doi.org/10.48550/arXiv.2612.21246). URL: <https://arxiv.org/abs/2612.21246v1>.

*Commentary.*

The argument f belongs to the monoid algebra of M. An exponent d divides s when s equals d+t for some t in M. Every common divisor of the support exponents must be an additive unit.

**Definition 1.2 (Atomicity of an element).**

$$\operatorname{AtomicElement}\left(f\right) \Leftrightarrow (\operatorname{Unit}\left(f\right) \lor \left(\exists l \in \operatorname{List}\left(R\right),\; \operatorname{prod}\left(l\right) = f \land \left(\forall g \in l,\; \operatorname{Irreducible}\left(g\right)\right)\right))$$

*Formalization.* `D5/S3/Algebra/BenelmekkiQuestion43Refutation.AtomicElement` (`✓ std3`).

*Citation.* Mohamed Benelmekki, Brahim Boulayat, and Ali Tamoussit (2026). *On the Atomicity of Exponential Puiseux Algebras*. DOI: [10.48550/arXiv.2612.21246](https://doi.org/10.48550/arXiv.2612.21246). URL: <https://arxiv.org/abs/2612.21246v1>.

*Commentary.*

The element f belongs to a multiplicative monoid R. A list may repeat a factor. Its product is the identity for the empty list.

**Definition 1.3 (The BF-property).**

$$\operatorname{BoundedNonunitProducts}\left(f\right) \Leftrightarrow (\exists N \in \mathbb{N},\; \forall l \in \operatorname{List}\left(R\right),\; (\operatorname{prod}\left(l\right) = f \land \left(\forall g \in l,\; \neg \operatorname{Unit}\left(g\right)\right)) \Rightarrow \operatorname{len}\left(l\right) \le N)$$

*Formalization.* `D5/S3/Algebra/BenelmekkiQuestion43Refutation.BoundedNonunitProducts` (`✓ std3`).

*Citation.* Mohamed Benelmekki, Brahim Boulayat, and Ali Tamoussit (2026). *On the Atomicity of Exponential Puiseux Algebras*. DOI: [10.48550/arXiv.2612.21246](https://doi.org/10.48550/arXiv.2612.21246). URL: <https://arxiv.org/abs/2612.21246v1>.

*Commentary.*

For a nonzero nonunit f, the bound applies to every finite list of nonunits with product f. The factors may be reducible.

**Definition 1.4 (Universal equivalence in either class).**

$$claim = ((\forall K \in Fields,\; \forall M \in Puiseux,\; \forall f \in \operatorname{MonoidAlgebra}\left(K, M\right),\; (f \ne 0 \land \left(\left(\neg \operatorname{Unit}\left(f\right)\right) \land \operatorname{ExponentPrimitive}\left(f\right)\right)) \Rightarrow (\operatorname{AtomicElement}\left(f\right) \Leftrightarrow \operatorname{BoundedNonunitProducts}\left(f\right))) \lor (\forall K \in Fields,\; \forall M \in Reduced,\; \forall f \in \operatorname{MonoidAlgebra}\left(K, M\right),\; (f \ne 0 \land \left(\left(\neg \operatorname{Unit}\left(f\right)\right) \land \operatorname{ExponentPrimitive}\left(f\right)\right)) \Rightarrow (\operatorname{AtomicElement}\left(f\right) \Leftrightarrow \operatorname{BoundedNonunitProducts}\left(f\right))))$$

*Formalization.* `D5/S3/Algebra/BenelmekkiQuestion43Refutation.claim` (`✓ std3`).

*Citation.* Mohamed Benelmekki, Brahim Boulayat, and Ali Tamoussit (2026). *On the Atomicity of Exponential Puiseux Algebras*. DOI: [10.48550/arXiv.2612.21246](https://doi.org/10.48550/arXiv.2612.21246). URL: <https://arxiv.org/abs/2612.21246v1>.

*Commentary.*

For each field K and each exponent monoid M in the stated class, A is the monoid algebra of M over K. A Puiseux monoid is an additive submonoid of the nonnegative rationals. In the reduced class, M is commutative, cancellative, and torsion-free and its only additive unit is zero. The same equivalence is asked for in the two classes.

**Theorem 1.5 (The equivalence fails in both classes).**

$$\neg ((\forall K \in Fields,\; \forall M \in Puiseux,\; \forall f \in \operatorname{MonoidAlgebra}\left(K, M\right),\; (f \ne 0 \land \left(\left(\neg \operatorname{Unit}\left(f\right)\right) \land \operatorname{ExponentPrimitive}\left(f\right)\right)) \Rightarrow (\operatorname{AtomicElement}\left(f\right) \Leftrightarrow \operatorname{BoundedNonunitProducts}\left(f\right))) \lor (\forall K \in Fields,\; \forall M \in Reduced,\; \forall f \in \operatorname{MonoidAlgebra}\left(K, M\right),\; (f \ne 0 \land \left(\left(\neg \operatorname{Unit}\left(f\right)\right) \land \operatorname{ExponentPrimitive}\left(f\right)\right)) \Rightarrow (\operatorname{AtomicElement}\left(f\right) \Leftrightarrow \operatorname{BoundedNonunitProducts}\left(f\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/BenelmekkiQuestion43Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/benelmekki-boulayat-tamoussit-question-4-3` (refuted) by `D5/S3/Algebra/BenelmekkiQuestion43Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benelmekki-boulayat-tamoussit-question-4-3","declaration_gid":"D5/S3/Algebra/BenelmekkiQuestion43Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohamed Benelmekki, Brahim Boulayat, and Ali Tamoussit (2026). *On the Atomicity of Exponential Puiseux Algebras*. DOI: [10.48550/arXiv.2612.21246](https://doi.org/10.48550/arXiv.2612.21246). URL: <https://arxiv.org/abs/2612.21246v1>.

*Commentary.*

Take the field with seven elements and the additive submonoid M of the nonnegative rationals generated by one third and the inverse powers of two. A sum of two elements of M can be zero only if both vanish, so M is reduced. In the monoid algebra take f = 1 − X. Its constant coefficient is one, so a common divisor of the support exponents must divide zero. Its degree one makes f a nonzero nonunit.

For two nonzero elements, the maximum support exponent of their product is the sum of their degrees. A nonzero element of degree zero is an invertible scalar. If two exponents of M sum to one third, the combined integer numerator from the thirds is at most one. It cannot be zero because clearing the dyadic denominator would force three to divide a power of two. Thus the combined numerator is one, both dyadic contributions vanish, and one exponent is zero. Every element of degree one third is therefore irreducible.

The coefficients 1, 2 and 4 in the field give the three irreducible factors 1 − cX^(1/3) of f. For every natural number n, repeated difference-of-squares factorization gives f as the product of 1 − X^(1/2^n) and all n factors 1 + X^(1/2^j) for j from 1 to n. The n+1 factors have positive degree and are nonunits. Their lengths violate every proposed bound.

This establishes the negative answer to Question 4.3. Question 4.2 concerns algebras of the particular exponential monoids generated by powers of a single parameter.

## References

- Truth anchor: `D5/S3/Algebra/BenelmekkiQuestion43Refutation.AtomicElement`
- Truth anchor: `D5/S3/Algebra/BenelmekkiQuestion43Refutation.BoundedNonunitProducts`
- Truth anchor: `D5/S3/Algebra/BenelmekkiQuestion43Refutation.ExponentPrimitive`
- Truth anchor: `D5/S3/Algebra/BenelmekkiQuestion43Refutation.claim`
- Truth anchor: `D5/S3/Algebra/BenelmekkiQuestion43Refutation.result`
