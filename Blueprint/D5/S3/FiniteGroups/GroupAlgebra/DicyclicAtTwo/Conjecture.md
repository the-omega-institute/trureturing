# Johnston–Rumynin Conjecture 9

## Abstract

Positive Grothendieck inclusion can hold for a nonsemiperfect local group algebra.

**Definition 1.1 (The semiperfectness equivalence).**

$$\forall (G: Type) [Group G] [Finite G] (p: \mathbb{N}) [Fact \operatorname{Prime}\left(p\right)], \operatorname{Semiperfect}\left(\operatorname{MonoidAlgebra}\left(\operatorname{LocalAt}\left(p\right), G\right)\right) \Leftrightarrow \operatorname{PositiveInclusion}\left(\operatorname{LocalAt}\left(p\right), G, \operatorname{ZMod}\left(p\right), \operatorname{fractionAt}\left(p\right), \operatorname{residueAt}\left(p\right)\right)$$

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.claim` (`✓ std3`).

*Citation.* Dylan Johnston and Dmitriy Rumynin (2026). *On a question by Roggenkamp about group algebras*. DOI: [10.1016/j.jalgebra.2025.09.014](https://doi.org/10.1016/j.jalgebra.2025.09.014). URL: <https://arxiv.org/abs/2507.21316v2>.

*Commentary.*

For every finite group G and prime p, the conjecture equates semiperfectness of the group algebra over the localization at p with inclusion of the positive Cartan image in the positive decomposition image. The positive classes are represented by actual finitely generated projective residue modules and actual rational modules, respectively. A stable finite free lattice gives the decomposition class by scalar extension to the residue field. Equality of classes uses the Grothendieck group of finitely generated left modules modulo the relations from short exact sequences.

**Theorem 1.2 (The dicyclic counterexample).**

$$\neg (\forall (G: Type) [Group G] [Finite G] (p: \mathbb{N}) [Fact \operatorname{Prime}\left(p\right)], \operatorname{Semiperfect}\left(\operatorname{MonoidAlgebra}\left(\operatorname{LocalAt}\left(p\right), G\right)\right) \Leftrightarrow \operatorname{PositiveInclusion}\left(\operatorname{LocalAt}\left(p\right), G, \operatorname{ZMod}\left(p\right), \operatorname{fractionAt}\left(p\right), \operatorname{residueAt}\left(p\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dylan Johnston and Dmitriy Rumynin (2026). *On a question by Roggenkamp about group algebras*. DOI: [10.1016/j.jalgebra.2025.09.014](https://doi.org/10.1016/j.jalgebra.2025.09.014). URL: <https://arxiv.org/abs/2507.21316v2>.

*Commentary.*

Take the dicyclic group of order twelve and p equal to two. Every simple module over the residue group algebra is isomorphic to the trivial module or to the two-dimensional module obtained by reducing the Eisenstein lattice. The trivial lattice and the Eisenstein lattice each give an actual rational representation. Additivity along a composition series supplies the class of every finitely generated residue module as a sum of these two classes with nonnegative multiplicities. A direct sum of the corresponding lattices realizes each such class. In particular this realizes the Cartan image of every finitely generated projective. The residue idempotent obstruction gives failure of semiperfectness for the same group and prime.

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.claim`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.result`
- Dependency: [D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction](Obstruction.md)
