# Cyclic gradings from coactions

## Abstract

Cyclic gradings and Kummer coordinates from a group algebra coaction.

Let K be a field, T a commutative K-algebra, and n a natural number. Write H for the additive group algebra of ZMod n over K and e_i for its basis element at i. Fix a K-algebra map rho from T to T tensor_K H. For the finite direct sum and the Kummer presentation assume n is positive. The construction includes n = 1 and remains valid when the characteristic divides n.

**Definition 1.1 (Right coaction identities).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.IsCoaction`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.IsCoaction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The counit sends e_i to 1 and the comultiplication sends e_i to e_i tensor e_i. Applying the counit in the second factor after rho and applying the right unitor gives the identity on T. Applying rho in the first factor after rho and reassociating gives the same map as applying comultiplication in the second factor after rho.

**Definition 1.2 (Weight spaces).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.weightSpace`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.weightSpace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The weight-i submodule is the kernel of rho minus the linear map sending x to x tensor e_i.

**Theorem 1.3 (Degree zero is the invariant space).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.mem_weightSpace_zero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.mem_weightSpace_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

An element has weight zero exactly when rho sends it to itself tensored with the identity of H.

**Definition 1.4 (The internal cyclic grading).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.grading`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.grading` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For positive n and a coaction, applying the j-th coefficient in the last factor of coassociativity puts that coefficient of rho(x) in weight j. The counit makes the sum of these coefficients equal to x. On a weight-i element all other coefficients vanish, which verifies the inverse on the direct sum. The algebra map property puts 1 in weight zero and products in the sum of the two weights.

**Theorem 1.5 (Recovery of the algebra map).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.gradingCoaction_eq`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.gradingCoaction_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For positive n and a coaction, the coaction of the constructed grading agrees with rho as a K-algebra map. Both agree on each homogeneous summand.

**Definition 1.6 (The coaction canonical map).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.canonicalMap`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.canonicalMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The map from T tensor_K T to T tensor_K H sends the pure tensor of a and b to (a tensor 1) rho(b).

**Theorem 1.7 (Scalar invariants from injectivity).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.scalar_of_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.scalar_of_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Suppose T is nontrivial and the canonical map is injective. For an invariant x, the images of x tensor 1 and 1 tensor x are equal. Faithfully flat exactness then writes x as the image of a scalar. Every nontrivial algebra over a field is faithfully flat as a module.

**Theorem 1.8 (Kummer coordinates from a coaction).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.exists_kummer_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.exists_kummer_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Suppose n is positive, T is nontrivial, rho satisfies the right coaction identities, every invariant is the image of a scalar, and 1 tensor e_1 has a preimage under the canonical map. Surjectivity supplies that preimage. There are units s in K and v in T, and a K-algebra equivalence from AdjoinRoot (X^n - C s) to T. It sends the root to v, which has weight one and whose n-th power is the scalar image of s. For every i, weight i is the image of the K-span of the i.val-th power of the adjoined root.

**Definition 1.9 (Affine schemes over the base field).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.affine`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.affine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A commutative K-algebra gives its spectrum over Spec K.

**Definition 1.10 (Right action in the affine presentation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.IsAffineRightAction`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.IsAffineRightAction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Let X = Spec T and G = Spec H over Spec K. A right action is a scheme morphism X times G to X over Spec K satisfying the unit and associativity diagrams. The diagrams use the affine tensor product comparisons, with group operations induced by the counit and comultiplication of H.

**Definition 1.11 (Pullback on coordinate rings).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.actionPullback`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.actionPullback` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Compose the product comparison from Spec (T tensor_K H) with the action morphism. The fully faithful affine Spec functor gives the corresponding K-algebra map from T to T tensor_K H.

**Theorem 1.12 (Kummer coordinates from the affine torsor comparison).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.exists_kummer_coordinate_of_affine_torsor`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.exists_kummer_coordinate_of_affine_torsor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For positive n, let X = Spec T carry a right action of G = Spec H. Assume T is nontrivial and the comparison from X times G to X times X, given by projection and action, is an isomorphism over Spec K. The action diagrams give the coaction identities on coordinate rings, and the torsor comparison gives bijectivity of the canonical map. The scalar invariants and the degree-one preimage give a unit s in K, a unit v in T of weight one whose n-th power is the scalar image of s, and a K-algebra equivalence from AdjoinRoot (X^n - C s) to T that sends the adjoined root to v. For every i, the equivalence sends the span of the i.val-th power of the adjoined root onto weight i for the action pullback. In the singleton fppf cover application, X to Spec K is surjective. Lifting a point of Spec K gives a prime of T, hence T is nontrivial. For the zero algebra, the spectrum is empty and the unique action has an isomorphism as its comparison, since both products are empty. The Kummer algebra is nonzero because the defining polynomial is monic of positive degree, so the zero algebra must be excluded.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.IsAffineRightAction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.IsCoaction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.actionPullback`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.affine`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.canonicalMap`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.exists_kummer_coordinate`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.exists_kummer_coordinate_of_affine_torsor`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.grading`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.gradingCoaction_eq`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.mem_weightSpace_zero`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.scalar_of_invariant`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.weightSpace`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate](Q43MuTorsorCoordinate.md)
