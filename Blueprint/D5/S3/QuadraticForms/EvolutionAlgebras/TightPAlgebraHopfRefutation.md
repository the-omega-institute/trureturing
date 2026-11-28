# Tight universal p-algebras and the automorphism Hopf algebra

## Abstract

Five coordinate idempotents over F2 refute the tight p-algebra Hopf identification.

**Definition 1.1 (Involution).**

$$\forall (x: B), s.\operatorname{hom}\left(s.\operatorname{hom}\left(x\right)\right) = x$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.Involution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

An involution on an associative commutative algebra is a linear, multiplicative endomorphism whose square is the identity. The algebra may be nonunital.

$$
s.\operatorname{hom}: \operatorname{NonUnitalAlgHom}\left(K, B, B\right)
$$

**Definition 1.2 (Ordered four-coefficient product).**

$$\operatorname{pProduct}\left(p, s, x, y\right) = p\left(0\right) \cdot (x \cdot y) + p\left(1\right) \cdot (x \cdot s.\operatorname{hom}\left(y\right)) + p\left(2\right) \cdot (s.\operatorname{hom}\left(x\right) \cdot y) + p\left(3\right) \cdot (s.\operatorname{hom}\left(x\right) \cdot s.\operatorname{hom}\left(y\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.pProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

Section 4 uses four independently chosen coefficients on the ordered terms. In particular the two terms with one involution can carry different coefficients.

**Definition 1.3 (Product representation).**

$$\operatorname{RepresentsProduct}\left(p, s, \rho\right) = (\forall (a: A), \forall (b: A), \rho\left(a \cdot b\right) = \operatorname{pProduct}\left(p, s, \rho\left(a\right), \rho\left(b\right)\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.RepresentsProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

The linear map carries each product in the source to the ordered four-term product in the target. The condition quantifies over all ordered pairs.

**Definition 1.4 (Tight universal mapping property).**

$$\operatorname{IsTight}\left(p, s, \rho\right) = ((\operatorname{RepresentsProduct}\left(p, s, \rho\right)) \land (\forall (C: \operatorname{Type}), [\operatorname{NonUnitalCommRing}\left(C\right)] [\operatorname{Module}\left(K, C\right)] [\operatorname{IsScalarTower}\left(K, C, C\right)] [\operatorname{SMulCommClass}\left(K, C, C\right)] \forall (t: \operatorname{Involution}\left(K, C\right)), \forall (\Sigma: \operatorname{LinearMap}\left(K, A, C\right)), (\operatorname{RepresentsProduct}\left(p, t, \Sigma\right)) \implies (\exists! (f: \operatorname{NonUnitalAlgHom}\left(K, B, C\right)), (\forall (x: B), f\left(s.\operatorname{hom}\left(x\right)\right) = t.\operatorname{hom}\left(f\left(x\right)\right)) \land (\forall (a: A), f\left(\rho\left(a\right)\right) = \Sigma\left(a\right)))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.IsTight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

Definition 3.2 and the preceding mapping property give the tight version. The distinguished map is a representation. Every representation for the same coefficients into an associative commutative algebra with involution factors uniquely by a linear multiplicative map. The factor map commutes with the involutions and intertwines the representing maps. Targets may have units, which factor maps may disregard.

**Definition 1.5 (Faithful representation).**

$$\operatorname{AdmitsFaithfulRepresentation}\left(K, A\right) = (\exists (p: \operatorname{Fin}\left(4\right) \to K), \exists (B: \operatorname{Type}), [\operatorname{NonUnitalCommRing}\left(B\right)] [\operatorname{Module}\left(K, B\right)] [\operatorname{IsScalarTower}\left(K, B, B\right)] [\operatorname{SMulCommClass}\left(K, B, B\right)] \exists (s: \operatorname{Involution}\left(K, B\right)), \exists (\rho: \operatorname{LinearMap}\left(K, A, B\right)), (\operatorname{RepresentsProduct}\left(p, s, \rho\right)) \land (\operatorname{Injective}\left(\rho\right)))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.AdmitsFaithfulRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

There is a choice of four coefficients and an associative commutative target with involution in which an injective linear map represents the product.

**Definition 1.6 (Hopf algebra representing the automorphism functor).**

$$(\forall (R: \operatorname{Type}), [\operatorname{CommRing}\left(R\right)] [\operatorname{Algebra}\left(K, R\right)] \forall (chi: \operatorname{AlgHom}\left(K, H, R\right)), \forall (\psi: \operatorname{AlgHom}\left(K, H, R\right)), \forall (x: \operatorname{TensorProduct}\left(K, R, A\right)), \left(\phi_{R}\right)\left(\operatorname{ofConv}\left(\operatorname{toConv}\left(chi\right) \cdot \operatorname{toConv}\left(\psi\right)\right)\right).\operatorname{val}\left(x\right) = \left(\phi_{R}\right)\left(chi\right).\operatorname{val}\left(\left(\phi_{R}\right)\left(\psi\right).\operatorname{val}\left(x\right)\right)) \land (\forall (R: \operatorname{Type}), [\operatorname{CommRing}\left(R\right)] [\operatorname{Algebra}\left(K, R\right)] \forall (S: \operatorname{Type}), [\operatorname{CommRing}\left(S\right)] [\operatorname{Algebra}\left(K, S\right)] \forall (f: \operatorname{AlgHom}\left(K, R, S\right)), \forall (chi: \operatorname{AlgHom}\left(K, H, R\right)), \forall (x: \operatorname{TensorProduct}\left(K, R, A\right)), \left(\phi_{S}\right)\left(\operatorname{comp}\left(f, chi\right)\right).\operatorname{val}\left(\operatorname{TensorProductMap}\left(\operatorname{toLinearMap}\left(f\right), \operatorname{LinearMapId}\left(A\right)\right)\left(x\right)\right) = \operatorname{TensorProductMap}\left(\operatorname{toLinearMap}\left(f\right), \operatorname{LinearMapId}\left(A\right)\right)\left(\left(\phi_{R}\right)\left(chi\right).\operatorname{val}\left(x\right)\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.RepresentsAut` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

Over every commutative unital base algebra, the algebra maps from the Hopf algebra correspond to all linear multiplicative automorphisms after extension of scalars. The correspondence takes Hopf convolution to composition and commutes with change of scalars.

$$
\forall (R: \operatorname{Type}), [\operatorname{CommRing}\left(R\right)] [\operatorname{Algebra}\left(K, R\right)] \phi_{R}: \operatorname{AlgHom}\left(K, H, R\right) \equiv \{g: \operatorname{NonUnitalAlgHom}\left(R, \operatorname{TensorProduct}\left(K, R, A\right), \operatorname{TensorProduct}\left(K, R, A\right)\right) \mid \operatorname{Bijective}\left(g\right)\}
$$

**Definition 1.7 (Perfect algebra).**

$$\operatorname{IsPerfect}\left(K, A\right) = (\operatorname{span}\left(K, \{a \cdot b \mid a,b \in A\}\right) = \operatorname{top})$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.IsPerfect` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The linear span of the pair products is the whole algebra.

**Definition 1.8 (Affirmative existence interpretation).**

$$\operatorname{claim} = \forall (K: \operatorname{Type}), [\operatorname{Field}\left(K\right)] \forall (A: \operatorname{Type}), [\operatorname{NonUnitalNonAssocRing}\left(A\right)] [\operatorname{Module}\left(K, A\right)] [\operatorname{IsScalarTower}\left(K, A, A\right)] [\operatorname{SMulCommClass}\left(K, A, A\right)] \forall (n: \mathbb{N}), \forall (b: \operatorname{Basis}\left(\operatorname{Fin}\left(n\right), K, A\right)), (\forall (i: \operatorname{Fin}\left(n\right)), \forall (j: \operatorname{Fin}\left(n\right)), (i \ne j) \implies ((b\left(i\right) \cdot b\left(j\right) = 0) \land (b\left(j\right) \cdot b\left(i\right) = 0))) \implies ((\operatorname{IsPerfect}\left(K, A\right)) \implies ((\operatorname{AdmitsFaithfulRepresentation}\left(K, A\right)) \implies (\exists (H: \operatorname{Type}), \exists (ring: \operatorname{CommRing}\left(H\right)), \exists (hopf: \operatorname{HopfAlgebra}\left(K, H\right)), \exists (representation: \operatorname{RepresentsAut}\left(K, A, H\right)), \exists (p: \operatorname{Fin}\left(4\right) \to K), \exists (T: \operatorname{Type}), [\operatorname{NonUnitalCommRing}\left(T\right)] [\operatorname{Module}\left(K, T\right)] [\operatorname{IsScalarTower}\left(K, T, T\right)] [\operatorname{SMulCommClass}\left(K, T, T\right)] \exists (s: \operatorname{Involution}\left(K, T\right)), \exists (\rho: \operatorname{LinearMap}\left(K, A, T\right)), (\operatorname{IsTight}\left(p, s, \rho\right)) \land ((\operatorname{Injective}\left(\rho\right)) \land (\exists (f: \operatorname{NonUnitalAlgHom}\left(K, T, H\right)), \operatorname{Bijective}\left(f\right))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

Question 38 in Section 2.2.5, “Hopf algebras and representations”, asks “For perfect evolution algebras of arbitrary dimension, is a faithful tight p-algebra isomorphic to the Hopf algebra representing 𝐀𝐮𝐭(A)?” The assertion treats every finite dimension over an arbitrary field, assuming a faithful associative commutative representation for some coefficient quadruple. A natural basis has zero mixed products in both orders. The conclusion asks for some coefficient quadruple whose tight representation is injective and whose tight algebra is isomorphic to a Hopf algebra representing the full automorphism functor. The isomorphism compares the underlying associative scalar algebras and transports the unit of the Hopf algebra to the tight algebra.

$$
\operatorname{claim}: \operatorname{Prop}
$$

**Theorem 1.9 (Five coordinates over the two-element field).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos (2024). *Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras*. DOI: [10.1007/s00574-024-00433-4](https://doi.org/10.1007/s00574-024-00433-4). URL: <https://arxiv.org/abs/2407.15769v2>.

*Commentary.*

In the five-coordinate algebra over the two-element field the basis vectors are pairwise orthogonal idempotents. Their squares span the algebra, so it is perfect. The identity map with the identity involution represents the ordinary multiplication faithfully. Every coordinate permutation gives a distinct automorphism and hence a distinct algebra map from the representing Hopf algebra to the field. An isomorphism would pull all 120 maps back to distinct characters of the tight algebra. Pairing a character with its composite with the involution gives an equivariant map to the two-coordinate algebra with swap. Its values on the five basis images determine the character by tight universality. Those paired values are idempotents and have zero mixed products in both orders. Left multiplication by a nonzero value isolates its coefficient in any linear relation. Independence bounds the support by two. Counting tuples with zero, one or two nonzero entries gives 1 + 5 × 3 + 10 × 9 = 106. The contradiction holds for every coefficient quadruple regardless of faithfulness of the tight map.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.AdmitsFaithfulRepresentation`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.Involution`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.IsPerfect`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.IsTight`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.RepresentsAut`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.RepresentsProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.pProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.result`
