# Maximal-ideal reductions of perfect free rank-two evolution algebras

## Abstract

Maximal-ideal reductions do not determine perfect rank-two evolution algebras.

**Definition 1.1 (PerfectEvolution).**

$$\forall (S : \operatorname{Type}), ([\operatorname{CommRing}\left(S\right)] \operatorname{PerfectEvolution}\left(S\right) = \{\mu : \operatorname{LinearMap}\left(S, (\operatorname{Fin}\left(2\right) \to S), \operatorname{LinearMap}\left(S, (\operatorname{Fin}\left(2\right) \to S), (\operatorname{Fin}\left(2\right) \to S)\right)\right), b : \operatorname{Basis}\left(\operatorname{Fin}\left(2\right), S, (\operatorname{Fin}\left(2\right) \to S)\right), \forall (i : \operatorname{Fin}\left(2\right)), (\forall (j : \operatorname{Fin}\left(2\right)), ((i \ne j) \Rightarrow (\mu\left(b\left(i\right), b\left(j\right)\right) = 0))), \operatorname{span}\left(S, \{\mu\left(x, y\right) \mid (x, y) : (\operatorname{Fin}\left(2\right) \to S) \times (\operatorname{Fin}\left(2\right) \to S)\}\right) = \operatorname{top}\})$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.PerfectEvolution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The carrier is the free rank-two module of functions from Fin 2 to S. The structure records its bilinear multiplication and a natural basis with zero mixed products between distinct basis vectors. These imply commutativity. Perfection says that the S-linear span of all products equals the whole module.

**Definition 1.2 (MultiplicativelyEquivalent).**

$$\forall (S : \operatorname{Type}), ([\operatorname{CommRing}\left(S\right)] \forall (M : \operatorname{Type}), ([\operatorname{AddCommGroup}\left(M\right)] [\operatorname{Module}\left(S, M\right)] \forall (\mu : \operatorname{LinearMap}\left(S, M, \operatorname{LinearMap}\left(S, M, M\right)\right)), (\forall (\nu : \operatorname{LinearMap}\left(S, M, \operatorname{LinearMap}\left(S, M, M\right)\right)), ((\operatorname{MultiplicativelyEquivalent}\left(S, \mu, \nu\right)) \Leftrightarrow (\exists (F : \operatorname{LinearEquiv}\left(S, M, M\right)), (\forall (x : M), (\forall (y : M), (F\left(\mu\left(x, y\right)\right) = \nu\left(F\left(x\right), F\left(y\right)\right)))))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.MultiplicativelyEquivalent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

An isomorphism is a linear equivalence preserving every product. The predicate works over any commutative coefficient ring and common module carrier, so it also applies over the quotient ring.

**Definition 1.3 (QuotientModule).**

$$\forall (S : \operatorname{Type}), ([\operatorname{CommRing}\left(S\right)] \forall (I : \operatorname{Ideal}\left(S\right)), (\operatorname{QuotientModule}\left(I\right) = ((\operatorname{Fin}\left(2\right) \to S)/(I \cdot \operatorname{top}))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.QuotientModule` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The carrier is the actual module quotient by the submodule I times the full free module. The scalar action of S/I on a representative is induced by multiplication by a representative in S.

**Definition 1.4 (quotientProduct).**

$$\operatorname{quotientProduct} \{S : \operatorname{Type}\} [\operatorname{CommRing}\left(S\right)] (I : \operatorname{Ideal}\left(S\right)) (\mu : \operatorname{LinearMap}\left(S, (\operatorname{Fin}\left(2\right) \to S), \operatorname{LinearMap}\left(S, (\operatorname{Fin}\left(2\right) \to S), (\operatorname{Fin}\left(2\right) \to S)\right)\right)) : \operatorname{LinearMap}\left((S/I), \operatorname{QuotientModule}\left(I\right), \operatorname{LinearMap}\left((S/I), \operatorname{QuotientModule}\left(I\right), \operatorname{QuotientModule}\left(I\right)\right)\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.quotientProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The ideal product submodule consists exactly of the vectors with both coordinates in I. Coordinate reduction therefore identifies the actual quotient with the free rank-two module over S/I. The reduced multiplication table extends bilinearly there and transports back to the actual quotient. Here the map mk indexed by I is the canonical projection from Fin 2 → S to QuotientModule I.

$$
\forall (S : \operatorname{Type}), ([\operatorname{CommRing}\left(S\right)] \forall (I : \operatorname{Ideal}\left(S\right)), (\forall (\mu : \operatorname{LinearMap}\left(S, (\operatorname{Fin}\left(2\right) \to S), \operatorname{LinearMap}\left(S, (\operatorname{Fin}\left(2\right) \to S), (\operatorname{Fin}\left(2\right) \to S)\right)\right)), (\forall (x : (\operatorname{Fin}\left(2\right) \to S)), (\forall (y : (\operatorname{Fin}\left(2\right) \to S)), (\operatorname{quotientProduct}\left(I, \mu\right)\left(\left(\operatorname{mk}_{I}\right)\left(x\right), \left(\operatorname{mk}_{I}\right)\left(y\right)\right) = \left(\operatorname{mk}_{I}\right)\left(\mu\left(x, y\right)\right))))))
$$

**Definition 1.5 (claim).**

$$(\operatorname{claim}) \Leftrightarrow (\forall (S : \operatorname{Type}), ([\operatorname{CommRing}\left(S\right)] \forall (A : \operatorname{PerfectEvolution}\left(S\right)), (\forall (B : \operatorname{PerfectEvolution}\left(S\right)), ((\forall (I : \operatorname{Ideal}\left(S\right)), ((I.\operatorname{IsMaximal}) \Rightarrow (\operatorname{MultiplicativelyEquivalent}\left((S/I), \operatorname{quotientProduct}\left(I, A.\operatorname{mul}\right), \operatorname{quotientProduct}\left(I, B.\operatorname{mul}\right)\right)))) \Rightarrow (\operatorname{MultiplicativelyEquivalent}\left(S, A.\operatorname{mul}, B.\operatorname{mul}\right))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.claim` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Question 4 asks “Do the reductions E/𝔪E at maximal ideals determine E?” The assertion here quantifies over commutative rings and pairs of perfect free rank-two evolution algebras over the same ring. It assumes a multiplicative linear equivalence of their actual quotient algebras over S/I at each maximal ideal I and concludes a multiplicative S-linear equivalence.

**Theorem 1.6 (result).**

$$\neg (\forall (S : \operatorname{Type}), ([\operatorname{CommRing}\left(S\right)] \forall (A : \operatorname{PerfectEvolution}\left(S\right)), (\forall (B : \operatorname{PerfectEvolution}\left(S\right)), ((\forall (I : \operatorname{Ideal}\left(S\right)), ((I.\operatorname{IsMaximal}) \Rightarrow (\operatorname{MultiplicativelyEquivalent}\left((S/I), \operatorname{quotientProduct}\left(I, A.\operatorname{mul}\right), \operatorname{quotientProduct}\left(I, B.\operatorname{mul}\right)\right)))) \Rightarrow (\operatorname{MultiplicativelyEquivalent}\left(S, A.\operatorname{mul}, B.\operatorname{mul}\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kmv-q4-finite-free-perfect-rank-two-reconstruction` (refuted) by `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kmv-q4-finite-free-perfect-rank-two-reconstruction","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Yolanda Cabrera Casado; Dolores Martín Barquero; Cándido Martín González (2022). *Two dimensional perfect evolution algebras over domains*. DOI: [10.1007/s10801-022-01196-1](https://doi.org/10.1007/s10801-022-01196-1). URL: <https://arxiv.org/abs/2204.08410v1>.

*Commentary.*

The domain classification in §4.2 and Theorem 1(2) gives unit cube conditions for the two-cycle family. This criterion already gives a negative instance over the localization of the integers at 3. The parameters 1 and 4 agree in its residue field, and the 2-adic valuations of 4 and 16 rule out rational cubes. The formal result uses a finite local nonreduced ring, the dual numbers over the field with three elements, with ε nonzero and ε² = 0. On the natural basis e, f set e² = f, f² = te and ef = 0, with t = 1 + ε and t = 1 respectively. Both parameters are units, so the squares span the module. Every maximal ideal contains ε, so the quotient products agree under the identity on the quotient module. For t = 1 the vector (1,1) is a nonzero idempotent. For t = 1 + ε an idempotent (x,y) satisfies y = x² and x = (1 + ε)x⁴. If the constant coefficient of x vanishes then x² = 0, so x and y vanish. Otherwise x is a unit and cancellation forces 1 = (1 + ε)x³. Every cube has zero ε-coefficient in characteristic three. The ε-coefficient on the right is the cube of the nonzero constant coefficient of x, which is a contradiction. Every multiplicative linear equivalence preserves nonzero idempotents.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.MultiplicativelyEquivalent`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.PerfectEvolution`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.QuotientModule`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.quotientProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result`
