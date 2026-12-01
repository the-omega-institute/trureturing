# The largest negative clique root and antisymmetry

## Abstract

Two connected graphs with singleton marks have identical largest-negative-root profiles and lie in different rooted homomorphism classes.

**Definition 1.1 (Antisymmetry of an order extending the root comparisons).**

$$claim \Leftrightarrow (\exists (R : Q \to Q \to Prop), (\forall (a b : Q), (\operatorname{R}\left(a, b\right)) \Rightarrow ((\operatorname{R}\left(b, a\right)) \Rightarrow (a = b))) \land (\forall (A B : P), (\operatorname{RootCompare}\left(A, B\right)) \Rightarrow (\operatorname{R}\left([A], [B]\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.claim` (`✓ std3`).

*Citation.* H. Teimoori Faal (2026). *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*. DOI: [10.48550/arXiv.2602.24151](https://doi.org/10.48550/arXiv.2602.24151). URL: <https://arxiv.org/abs/2602.24151v1>.

*Commentary.*

The first question of Section 7, Open Problems, item 6 (Homomorphism Order and Root Monotonicity) asks whether the largest negative root induces a partial order on rooted graph pairs compatible with graph homomorphisms. Under pointwise weak comparison of the root profiles, the proposition asks whether every comparison can be retained in an antisymmetric relation even after identifying pairs by mutual rooted homomorphism.

Section 2.3 defines ζ_G(B;y) for fixed y in [0,1] as the greatest negative real zero in x, with value −∞ when no negative root exists. The Lean predicate below uses actual greatest negative real roots at every real y > 0. For the two witnesses, the polynomial identity also determines their common actual greatest negative real root at y = 0.

$P$ consists of pairs of a connected simple graph on Fin n, for arbitrary n, and a marked vertex subset. $Q$ is its quotient by homomorphisms in both directions that send each marked vertex into the target marked set. On singleton marks this means sending the marked vertex to the marked vertex. $[A]$ is the class of the pair $A$.

The predicate $\operatorname{RootCompare}\left(A, B\right)$ requires that at each positive real parameter y both largest negative real roots exist and the root for A is at most the root for B. A largest negative real root r is negative, makes the evaluation zero, and is at least as large as every negative real zero at the same parameter. Evaluations use the polynomial of Definition 2.1 through `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.C_B`, with real inputs cast to the complex numbers.

**Theorem 1.2 (Two graphs with equal root profiles and distinct classes).**

$$\neg (\exists (R : Q \to Q \to Prop), (\forall (a b : Q), (\operatorname{R}\left(a, b\right)) \Rightarrow ((\operatorname{R}\left(b, a\right)) \Rightarrow (a = b))) \land (\forall (A B : P), (\operatorname{RootCompare}\left(A, B\right)) \Rightarrow (\operatorname{R}\left([A], [B]\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result` (`✓ std3`). ∎

*Resolves.* `Problems/teimoori-faal-2026-root-homomorphism-order` (refuted) by `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"teimoori-faal-2026-root-homomorphism-order","declaration_gid":"D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* H. Teimoori Faal (2026). *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*. DOI: [10.48550/arXiv.2602.24151](https://doi.org/10.48550/arXiv.2602.24151). URL: <https://arxiv.org/abs/2602.24151v1>.

*Commentary.*

On vertices 0 through 5, take the six-cycle G and the graph H with five-cycle 0–1–2–3–4–0 and leaf 5 attached to 0. Both graphs are connected. Mark vertex 1 in each. Each clique list consists of the empty clique, six vertices and six edges. One vertex and two edges contain the mark. The two evaluations therefore equal $1+(5+y)x+(4+2y)x^{2}$.

For each real y > 0, the discriminant is $y^{2}+2y+9$. It is positive, the leading coefficient is positive and the discriminant is strictly less than the square of 5 + y. The larger quadratic root is therefore real and negative. This root gives both weak comparisons at every positive y, in particular for 0 < y ≤ 1.

At y = 0 the shared quadratic is 1 + 5x + 4x² = (1 + x)(1 + 4x), with negative roots −1 and −1/4. Its greatest negative real root is −1/4 in both graphs. This endpoint calculation from the polynomial identity extends the obstruction to the full source interval [0,1]. The −∞ convention is never needed for these witnesses.

A homomorphism from H to G would pull the two-coloring of G back to a two-coloring of the odd cycle in H. Thus there is no such homomorphism even with the marks forgotten. The witnesses lie in distinct rooted isomorphism classes and in distinct mutual rooted homomorphism classes. Any relation containing both comparisons violates antisymmetry on these classes. This refutes the first question of item 6 under pointwise weak root comparison. The second question, asking for a classification of minimal obstructions under the proposed order, remains separate.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.C_B`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result`
- Dependency: [D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable](FaalNonStable.md)
