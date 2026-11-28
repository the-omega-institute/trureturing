# Automorphisms and faithful representations in Question 38

## Abstract

A perfect evolution algebra with nontrivial automorphisms admits no faithful representation.

The representation law of §4 uses four coefficients and the shared product `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.pProduct`. The map s.hom is the multiplicative linear involution.

$$
\forall (K : \operatorname{Type} 0), ([\operatorname{Field}\left(K\right)] \forall (B : \operatorname{Type} w), ([\operatorname{NonUnitalCommRing}\left(B\right)] [\operatorname{Module}\left(K, B\right)] \forall (p : \operatorname{Fin}\left(4\right) \to K), (\forall (s : \operatorname{Involution}\left(K, B\right)), (\forall (x : B), (\forall (y : B), (\operatorname{pProduct}\left(p, s, x, y\right) = p\left(0\right) \cdot (x \times y) + p\left(1\right) \cdot (x \times s.\operatorname{hom}\left(y\right)) + p\left(2\right) \cdot (s.\operatorname{hom}\left(x\right) \times y) + p\left(3\right) \cdot (s.\operatorname{hom}\left(x\right) \times s.\operatorname{hom}\left(y\right))))))))
$$

**Definition 1.1 (TrivialAut).**

$$\forall (K : \operatorname{Type} u), (\forall (V : \operatorname{Type} v), ([\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall (\mu : \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right)), (\left(\operatorname{TrivialAut}^{u, v}\right)\left(\mu\right) = \forall (g : \operatorname{LinearEquiv}\left(K, V, V\right)), ((\forall (a : V), (\forall (b : V), (g\left(\mu\left(a, b\right)\right) = \mu\left(g\left(a\right), g\left(b\right)\right)))) \Rightarrow (g = \operatorname{LinearEquiv}.\operatorname{refl}\left(K, V\right))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.TrivialAut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every multiplicative K-linear equivalence of V with itself is the identity.

**Definition 1.2 (NoFaithfulRepresentation).**

$$\forall (K : \operatorname{Type} 0), (\forall (V : \operatorname{Type} v), ([\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall (\mu : \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right)), (\left(\operatorname{NoFaithfulRepresentation}^{v, w}\right)\left(\mu\right) = \forall (B : \operatorname{Type} w), ([\operatorname{NonUnitalCommRing}\left(B\right)] [\operatorname{Module}\left(K, B\right)] [\operatorname{IsScalarTower}\left(K, B, B\right)] [\operatorname{SMulCommClass}\left(K, B, B\right)] \forall (p : \operatorname{Fin}\left(4\right) \to K), (\forall (s : \operatorname{Involution}\left(K, B\right)), (\forall (\rho : \operatorname{LinearMap}\left(K, V, B\right)), ((\operatorname{Function}.\operatorname{Injective}\left(\rho\right)) \Rightarrow ((\forall (a : V), (\forall (b : V), (\rho\left(\mu\left(a, b\right)\right) = \operatorname{pProduct}\left(p, s, \rho\left(a\right), \rho\left(b\right)\right)))) \Rightarrow (\operatorname{False})))))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.NoFaithfulRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

The source field is in Type 0. The source carrier and target have independent universes v and w, in that order. At each target universe the predicate excludes all associative commutative K-algebras there, including nonunital, nonreduced and infinite-dimensional ones. The representation law holds for every ordered pair of source elements.

**Definition 1.3 (claim).**

$$\operatorname{claim} = \forall (K : \operatorname{Type} 0), (\forall (V : \operatorname{Type} 0), ([\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] [\operatorname{FiniteDimensional}\left(K, V\right)] \forall (\mu : \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right)), ((\operatorname{IsEvolutionAlgebra}\left(\mu\right)) \Rightarrow ((\operatorname{square}\left(\mu\right) = \operatorname{top}) \Rightarrow (\left(\operatorname{TrivialAut}^{0, 0}\right)\left(\mu\right) \Leftrightarrow \left(\operatorname{NoFaithfulRepresentation}^{0, 0}\right)\left(\mu\right))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.claim` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

$$
\operatorname{claim} : \operatorname{Prop}
$$

Question 38 asks “Is Aut(A)=1 equivalent to the non-existence of faithful associative commutative representations?” The source field, source space and representation targets are in Type 0. The conditions on μ require a natural basis and that the span of all products be the whole space.

**Theorem 1.4 (result).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kmv-q38-representation-automorphism` (refuted) by `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kmv-q38-representation-automorphism","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

Over 𝔽₂ take a natural basis e₀, e₁, f with e₀² = e₀, e₁² = e₁ and f² = e₀ + e₁ + f. The squares span the space. Swapping e₀ and e₁ and fixing f is a nonidentity multiplicative linear automorphism. The subalgebra on x = e₀ + e₁ and y = f has x² = x, y² = x + y and xy = yx = 0. This is the A₃,₁ obstruction of Cabrera Casado et al., Theorem 3.10. In every target universe the image equations for each coefficient quadruple force the image of x to vanish, which contradicts injectivity. The result uses this obstruction at target universe zero.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.NoFaithfulRepresentation`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.TrivialAut`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.pProduct`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation](TightPAlgebraHopfRefutation.md)
