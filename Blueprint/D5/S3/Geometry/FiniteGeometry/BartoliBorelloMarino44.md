# Bartoli–Borello–Marino Question 4.4

## Abstract

A difference of Frobenius powers gives a new class of minimum-rank saturating systems.

**Theorem 1.1 (A minimum-rank system outside the Moore classes).**

$$\operatorname{dim}_{F}\left(U\right) = 7 \land \operatorname{Cov}_{2}\left(U\right) \land \neg\operatorname{Cov}_{1}\left(U\right) \land (\forall V, \operatorname{Cov}_{2}\left(V\right) \Rightarrow \operatorname{dim}_{F}\left(U\right) \le \operatorname{dim}_{F}\left(V\right)) \land (\forall s, T, \neg(T\left(L_{U}\right) \subseteq L_{s}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result` (`✓ std3`). ∎

*Resolves.* `Problems/bartoli-borello-marino-2024-question-4-4` (proved) by `D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bartoli-borello-marino-2024-question-4-4","declaration_gid":"D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Daniele Bartoli and Martino Borello and Giuseppe Marino (2024). *Saturating linear sets of minimal rank*. DOI: [10.1016/j.ffa.2024.102390](https://doi.org/10.1016/j.ffa.2024.102390). URL: <https://arxiv.org/abs/2306.17081v2>.

*Commentary.*

Let F be a finite field of odd order q and let E be a degree-five extension. In the display, Cov with index r means that every vector lies in the E-span of at most r vectors of the indicated F-subspace. The system U consists of (x, x^q−x^(q^4), a, b) with x in E and a,b in F.

The first three clauses give dimension 7 and saturation rank exactly two. The fourth compares U with every two-covering F-subspace V of E⁴. A projective point set L is the set of E-rays of its nonzero vectors. The final clause applies to every E-automorphism σ and invertible σ-semilinear transformation T in four coordinates, with T acting on E-rays.

The comparison set L with index s comes from the graph of x ↦ x^(q^s) with two free F-coordinates. In degree five, s=1 is Theorem 2.1 and the four values 1 through 4 exhaust Remark 2.2. The case q=3 answers the existential question.

The norm makes the difference graph scattered and gives complementary scalar copies for saturation. Rescalings and one shear give the dimension lower bound. The size of the first-coordinate projective line forces its preservation. Subtracting representatives in one quotient fiber gives an injective graph block. Comparing the five Frobenius coefficients then forces its second column to vanish.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result`
