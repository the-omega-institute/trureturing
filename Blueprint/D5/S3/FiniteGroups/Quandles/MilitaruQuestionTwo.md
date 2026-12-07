# A centerless group with no rack realization

## Abstract

A group of order 1280 with trivial center is excluded as the full automorphism group of every rack. This answers both branches of Militaru's Question 2.

**Definition 1.1 (The two realization alternatives).**

$$claim : Prop$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.claim` (`✓ std3`).

*Citation.* Gigel Militaru (2026). *Which groups are automorphism groups of racks?*. DOI: [10.48550/arXiv.2612.01235](https://doi.org/10.48550/arXiv.2612.01235). URL: <https://arxiv.org/abs/2612.01235v1>.

*Commentary.*

Question 2 asks whether every finite group with trivial center is the automorphism group of a finite rack, or of a finite quandle. The right translation by y sends x to x ◁ y, which is Shelf.act y x in Lean. A rack requires all these translations to be bijective and operation-preserving. A quandle additionally requires x ◁ x = x. Each realization alternative chooses a carrier, a structure on that carrier and a finiteness proof. The isomorphism is with the group of all operation-preserving permutations.

**Theorem 1.2 (Neither realization exists for the same group).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.result` (`✓ std3`). ∎

*Resolves.* `Problems/militaru-2026-question-2-rack-automorphism-groups` (refuted) by `D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"militaru-2026-question-2-rack-automorphism-groups","declaration_gid":"D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Gigel Militaru (2026). *Which groups are automorphism groups of racks?*. DOI: [10.48550/arXiv.2612.01235](https://doi.org/10.48550/arXiv.2612.01235). URL: <https://arxiv.org/abs/2612.01235v1>.

*Commentary.*

Over the field with sixteen elements, form the group of pairs with product (v,z)(w,t) = (v+w,z+t+vw²). An element s of order five acts by (v,z) ↦ (λv,λ³z), with λ of order five. The resulting semidirect product has order 1280 and trivial center. The map that fixes s and sends (v,z) to (v,z+v⁸) is a class-preserving outer automorphism.

In a rack with this full automorphism group, each orbit representative supplies its stabilizer H and its right translation c. The subgroup H is self-normalizing in the centralizer of c. For nonidentity c, that centralizer is a finite prime-power group, so H equals it. When c is the identity, H meets the complement up to conjugacy. In that position H is the complement, the subgroup with zero first field coordinate, or the entire group. The outer automorphism preserves the simultaneous conjugacy class of every such pair.

Matching the pairs gives an orbitwise permutation that intertwines the original action with its twist by the outer automorphism and respects the right translations. The permutation is a rack automorphism, so it belongs to the assumed full automorphism group and induces an inner automorphism. This contradiction excludes every rack carrier. A quandle has an underlying rack with the same automorphism group.

## References

- Truth anchor: `D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.claim`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.result`
