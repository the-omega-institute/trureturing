# The dicyclic group algebra at two

## Abstract

The localization at two of the dicyclic group algebra is nonsemiperfect.

**Theorem 1.1 (Failure of semiperfectness).**

$$\neg \operatorname{Semiperfect}\left(\operatorname{MonoidAlgebra}\left(\mathit{LocalTwo}, \mathit{Dic12}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.dic12_not_semiperfect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dylan Johnston and Dmitriy Rumynin (2026). *On a question by Roggenkamp about group algebras*. DOI: [10.1016/j.jalgebra.2025.09.014](https://doi.org/10.1016/j.jalgebra.2025.09.014). URL: <https://arxiv.org/abs/2507.21316v2>.

*Commentary.*

Let G be the dicyclic group of order twelve, with generators a and b of orders three and four. Write z for the central involution b squared. The claim under negation is semiperfectness of the group algebra over the localization of the integers at two. Its meaning is that the Jacobson quotient is semisimple and every idempotent in that quotient lifts.

Coefficient reduction reflects units by applying the determinant criterion to the left regular action. Its kernel lies in the Jacobson radical. Idempotents congruent modulo a Jacobson radical are conjugate by a unit, so semiperfectness would lift every residue idempotent. The concrete residue idempotent has coefficients one at the identity and zero at z. After removing the trivial cubic block and projecting to the negative z eigenspace, a rational lift would have dimension divisible by four. The determinant of the conjugate-linear action of b gives this divisibility. The regular trace transfers it to a coefficient congruence incompatible with those two residue coefficients.

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.dic12_not_semiperfect`
