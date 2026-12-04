# The dicyclic group algebra at two

## Abstract

The localization at two of the dicyclic group algebra is nonsemiperfect.

**Definition 1.1 (The group).**

$$\mathit{Dic12} = \mathit{QuaternionGroup}\left(3\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.Dic12` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Mathlib's generalized quaternion group at parameter three has order twelve.

**Definition 1.2 (The cubic generator).**

$$a = \mathit{QuaternionGroup}.a\left(2\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.a` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index is taken in ZMod 6.

**Definition 1.3 (The order-four generator).**

$$b = \mathit{QuaternionGroup}.\mathit{xa}\left(0\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.b` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index is taken in ZMod 6.

**Definition 1.4 (The central involution).**

$$z = \mathit{QuaternionGroup}.a\left(3\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.z` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index is taken in ZMod 6.

**Theorem 1.5 (Relations of the generators).**

$$\mathit{Fintype}.\mathit{card}\left(\mathit{Dic12}\right) = 12 \land a^{3} = 1 \land b^{2} = z \land z^{2} = 1 \land b \cdot a = (a \cdot a) \cdot b$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.dic12_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

These five identities fix the order of the group and the action of b on the cubic generator.

**Definition 1.6 (The residue field).**

$$\mathit{Residue} = \mathit{ZMod}\left(2\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.Residue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficients are integers modulo two.

**Definition 1.7 (The residue group algebra).**

$$\mathit{ResidueGroupRing} = \mathit{MonoidAlgebra}\left(\mathit{Residue}, \mathit{Dic12}\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.ResidueGroupRing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The monoid algebra uses the multiplication of the dicyclic group.

**Definition 1.8 (Residue group element).**

$$\forall (g: \mathit{Dic12}), \mathit{groupBasis}\left(g\right) = \mathit{MonoidAlgebra}.\mathit{of}\left(\mathit{Residue}, \mathit{Dic12}, g\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.groupBasis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The element g has coefficient one at g and zero at every other group element.

**Definition 1.9 (The cubic norm element).**

$$\mathit{cubicNorm}\left(R\right) = 1 + \mathit{MonoidAlgebra}.\mathit{of}\left(R, \mathit{Dic12}, a\right) + \mathit{MonoidAlgebra}.\mathit{of}\left(R, \mathit{Dic12}, a \cdot a\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient type R is any semiring.

**Definition 1.10 (The residue cubic norm).**

$$\mathit{cubicSum} = \mathit{cubicNorm}\left(\mathit{Residue}\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This specializes the cubic norm to residue coefficients.

**Theorem 1.11 (Centrality of the involution).**

$$\forall (g: \mathit{Dic12}), z \cdot g = g \cdot z$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.z_commutes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centrality identity holds for every group element.

**Theorem 1.12 (Centrality of the cubic norm).**

$$\forall (x: \mathit{MonoidAlgebra}\left(R, \mathit{Dic12}\right)), \mathit{cubicNorm}\left(R\right) \cdot x = x \cdot \mathit{cubicNorm}\left(R\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicNorm_central` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient type R is any commutative semiring. Conjugation permutes the two nonidentity cubic terms.

**Theorem 1.13 (The square of the cubic norm).**

$$\mathit{cubicNorm}\left(R\right) \cdot \mathit{cubicNorm}\left(R\right) = (3: R) \cdot \mathit{cubicNorm}\left(R\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicNorm_mul_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient type R is any commutative ring. The dot on the right denotes scalar multiplication.

**Definition 1.14 (The ideal at two).**

$$\mathit{primeTwo} = \mathit{Ideal}.\mathit{span}\left(\{2\}\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.primeTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The singleton generator is the integer two.

**Definition 1.15 (Primality of the ideal).**

$$\mathit{Ideal}.\mathit{IsPrime}\left(\mathit{primeTwo}\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.instIsPrimeIntPrimeTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ideal generated by two is prime in the integers.

**Definition 1.16 (Localization at two).**

$$\mathit{LocalTwo} = \mathit{Localization}.\mathit{AtPrime}\left(\mathit{primeTwo}\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.LocalTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The denominators are the odd integers.

**Definition 1.17 (The fraction map).**

$$\mathit{localTwoToRat}: \mathit{LocalTwo} \Rightarrow \mathbb{Q}$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.localTwoToRat` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ring homomorphism sends the fraction represented by integers x and y with y odd to x divided by y in the rationals.

**Definition 1.18 (The residue map).**

$$\mathit{localTwoResidue}: \mathit{LocalTwo} \Rightarrow \mathit{Residue}$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.localTwoResidue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ring homomorphism sends the fraction represented by x and odd y to the residue of x times the inverse of the residue of y.

**Definition 1.19 (Semiperfectness).**

$$\mathit{Semiperfect}\left(R\right) \Leftrightarrow (\mathit{IsSemisimpleRing}\left((R/\mathit{Ring}.\mathit{jacobson}\left(R\right))\right) \land (\forall (e: (R/\mathit{Ring}.\mathit{jacobson}\left(R\right))), \mathit{IsIdempotentElem}\left(e\right) \implies \exists (x: R), \mathit{IsIdempotentElem}\left(x\right) \land \mathit{Ideal}.\mathit{Quotient}.\mathit{mk}\left(\mathit{Ring}.\mathit{jacobson}\left(R\right), x\right) = e))$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.Semiperfect` (`✓ std3`).

*Citation.* Dylan Johnston and Dmitriy Rumynin (2026). *On a question by Roggenkamp about group algebras*. DOI: [10.1016/j.jalgebra.2025.09.014](https://doi.org/10.1016/j.jalgebra.2025.09.014). URL: <https://arxiv.org/abs/2507.21316v2>.

*Commentary.*

For a ring R, the Jacobson quotient must be semisimple. Every idempotent of that quotient must be the image of an idempotent of R.

**Definition 1.20 (Semiperfectness at two).**

$$\mathit{nonsemiperfectClaim} = \mathit{Semiperfect}\left(\mathit{MonoidAlgebra}\left(\mathit{LocalTwo}, \mathit{Dic12}\right)\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.nonsemiperfectClaim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the proposition asserted for the dicyclic group algebra over the localization at two.

**Theorem 1.21 (Failure of semiperfectness).**

$$\neg \operatorname{Semiperfect}\left(\operatorname{MonoidAlgebra}\left(\mathit{LocalTwo}, \mathit{Dic12}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.dic12_not_semiperfect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dylan Johnston and Dmitriy Rumynin (2026). *On a question by Roggenkamp about group algebras*. DOI: [10.1016/j.jalgebra.2025.09.014](https://doi.org/10.1016/j.jalgebra.2025.09.014). URL: <https://arxiv.org/abs/2507.21316v2>.

*Commentary.*

Let G be the dicyclic group of order twelve, with generators a and b of orders three and four. Write z for the central involution b squared. The claim under negation is semiperfectness of the group algebra over the localization of the integers at two. Its meaning is that the Jacobson quotient is semisimple and every idempotent in that quotient lifts.

Coefficient reduction reflects units by applying the determinant criterion to the left regular action. Its kernel lies in the Jacobson radical. Idempotents congruent modulo a Jacobson radical are conjugate by a unit, so semiperfectness would lift every residue idempotent. The concrete residue idempotent has coefficients one at the identity and zero at z. After removing the trivial cubic block and projecting to the negative z eigenspace, a rational lift would have dimension divisible by four. The determinant of the conjugate-linear action of b gives this divisibility. The regular trace transfers it to a coefficient congruence incompatible with those two residue coefficients.

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.Dic12`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.LocalTwo`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.Residue`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.ResidueGroupRing`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.Semiperfect`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.a`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.b`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicNorm`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicNorm_central`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicNorm_mul_self`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.cubicSum`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.dic12_not_semiperfect`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.dic12_relations`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.groupBasis`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.instIsPrimeIntPrimeTwo`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.localTwoResidue`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.localTwoToRat`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.nonsemiperfectClaim`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.primeTwo`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.z`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.z_commutes`
