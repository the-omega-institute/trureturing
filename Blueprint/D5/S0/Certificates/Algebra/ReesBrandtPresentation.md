# Ordinary presentations of Brandt monoids

## Abstract

Finite presentations transfer between a Brandt monoid on finitely many blocks and its label group.

**Definition 1.1 (Finite ordinary presentation).**

Lean statement: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.MonoidFinitePresentation`

*Formalization.* `D5/S0/Certificates/Algebra/ReesBrandtPresentation.MonoidFinitePresentation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

A finite alphabet and finitely many equations between free monoid words present the monoid when the generated congruence gives it up to multiplicative equivalence. The empty word represents the global identity.

**Theorem 1.2 (Invariance under isomorphism).**

Lean statement: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.congr`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesBrandtPresentation.congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

A multiplicative equivalence transports the presentation to the other monoid.

**Theorem 1.3 (A finite alphabet generates).**

Lean statement: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.isMulFG`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesBrandtPresentation.isMulFG` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

Every finite ordinary presentation provides a finite generating set.

**Theorem 1.4 (An empty alphabet presents a singleton).**

Lean statement: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.of_subsingleton`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesBrandtPresentation.of_subsingleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

The empty alphabet and no equations present every singleton monoid.

**Theorem 1.5 (Finite presentation and the local group).**

Lean statement: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.presentation_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesBrandtPresentation.presentation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hayrullah Ayık; Nik Ruškuc (1999). *Generators and relations of Rees matrix semigroups*. DOI: [10.1017/S0013091500020472](https://doi.org/10.1017/S0013091500020472). URL: <https://doi.org/10.1017/S0013091500020472>.

*Commentary.*

On any nonempty finite block type, the Brandt monoid has a finite ordinary presentation exactly when its label group has a finite group presentation. Signed local generators, block connectors and the absorbing zero present the Brandt monoid. The local identity remains distinct from the empty word in the multiple-block case. Conversely, only relations with nonzero value are needed to compare words evaluating to the same nonzero element. Projecting those relations to labels and expressing each signed letter by a word in the base block gives a finite group presentation. This is the Brandt case of the finiteness theory of Ayik and Ruskuc.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.MonoidFinitePresentation`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.congr`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.isMulFG`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.of_subsingleton`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesBrandtPresentation.presentation_iff`
- Dependency: [D5/S0/Certificates/Algebra/ReesPartialInner](ReesPartialInner.md)
