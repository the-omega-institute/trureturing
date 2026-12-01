# Finiteness of Rees partial inner monoids

## Abstract

The block types and the central quotient decide ordinary finite generation and presentation.

Let I and Lambda be arbitrary nonempty types, G any group, and P any Lambda-by-I matrix with entries in G. Use the partial maps of Definition 3.8 and write H for G modulo its center.

**Theorem 1.1 (Finite generation).**

$$\operatorname{FG}\left(\operatorname{Inn}\left(S\right)\right) \iff \operatorname{Finite}\left(I\right) \land \operatorname{Finite}\left(Lambda\right) \land \operatorname{FG}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

The partial inner monoid is finitely generated exactly when both index types are finite and H is finitely generated as a group. A finite generating set supplies finitely many endpoints and labels, while arbitrary local loops force every block and every group label to be reached. In the other direction, connectors to one fixed block and generators in that block generate all arrows.

**Theorem 1.2 (Generation allowing inversion).**

$$\operatorname{InvFG}\left(\operatorname{Inn}\left(S\right)\right) \iff \operatorname{Finite}\left(I\right) \land \operatorname{Finite}\left(Lambda\right) \land \operatorname{FG}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_inverse_fg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

The same criterion holds when the generators must generate the whole inverse-closed submonoid. Adding the inverse of each generator to the alphabet makes the ordinary multiplicative closure inverse-closed, because partial-map inversion reverses the order of composition.

**Theorem 1.3 (Finite presentation).**

$$\operatorname{FP}\left(\operatorname{Inn}\left(S\right)\right) \iff \operatorname{Finite}\left(I\right) \land \operatorname{Finite}\left(Lambda\right) \land \operatorname{FP}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fp_iff` (`✓ std3`). ∎

*Resolves.* `Problems/araujo-2026-rees-partial-inner-finiteness` (proved) by `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fp_iff` and `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fg_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"araujo-2026-rees-partial-inner-finiteness","declaration_gid":"D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fp_iff","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"araujo-2026-rees-partial-inner-finiteness","declaration_gid":"D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fg_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

The partial inner monoid has a finite ordinary monoid presentation exactly when both index types are finite and H has a finite group presentation. A monoid presentation uses equations in the multiplication and identity signature. The result also covers a single block with nontrivial G, where the monoid is H with zero adjoined, and the singleton Rees carrier, where the partial inner monoid has just one element.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fg_iff`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fp_iff`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_inverse_fg_iff`
- Dependency: [D5/S0/Certificates/Algebra/ReesBrandtPresentation](ReesBrandtPresentation.md)
- Dependency: [D5/S0/Certificates/Algebra/ReesPartialInner](ReesPartialInner.md)
