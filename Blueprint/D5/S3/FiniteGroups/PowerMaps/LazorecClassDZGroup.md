# Cyclic Sylow subgroups and power fibers

## Abstract

Lazorec's set-image divisibility in finite groups with cyclic Sylow subgroups.

**Definition 1.1 (Lazorec's class D).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], G \in \mathcal{D} \Leftrightarrow \left(\forall n \in \mathbb{N},\; \forall L \in \operatorname{Set}\left(G\right),\; \left(n > 0 \land \left(L \ne \varnothing \land \lvert N_{n,L} \rvert > 0\right)\right) \Rightarrow \lvert N_{n,L} \rvert \mid \lvert \mathcal{P}^{*}(G) \rvert^{\lvert L \rvert}\right)$$

*Formalization.* `D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup.classD` (`✓ std3`).

*Citation.* Mihai-Silviu Lazorec (2026). *A set theoretic version of equations on groups*. DOI: [10.1007/s13366-026-00844-y](https://doi.org/10.1007/s13366-026-00844-y). URL: <https://arxiv.org/abs/2603.27026v1>.

*Commentary.*

For a positive exponent n and a nonempty target L, N(n,L) counts the subsets whose pointwise n-th power image equals L. Attainability means that this count is positive. The right-hand side uses the number of nonempty subsets of G raised to the cardinality of L. An image equal to a nonempty L automatically comes from a nonempty subset.

**Theorem 1.2 (Index-th roots in a quotient coset).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], \forall p \in \mathbb{N},\; [\operatorname{Prime}\left(p\right)], \forall P \in Sylow_{p}(G),\; [\operatorname{Normal}\left(P\right)], [\operatorname{IsCyclic}\left(P\right)], \forall q \in G/P,\; \left(\left(\exists x \in G,\; x \in C_{G}(P) \land \operatorname{quot}\left(x\right) = q\right) \Rightarrow \lvert \{ x: G \mid \operatorname{quot}\left(x\right) = q \land x^{[G:P]} = 1 \} \rvert = 1\right) \land \left(\neg(\exists x \in G,\; x \in C_{G}(P) \land \operatorname{quot}\left(x\right) = q) \Rightarrow \lvert \{ x: G \mid \operatorname{quot}\left(x\right) = q \land x^{[G:P]} = 1 \} \rvert = \lvert P \rvert\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup.root_coset_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mathlib contributors (2026). *Finite groups with cyclic Sylow subgroups in Mathlib*. URL: <https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean>.

*Commentary.*

The quotient map is quot, and C_G(P) is the centralizer of P. Schur–Zassenhaus gives a root representative in each coset. A centralizing representative commutes with its translates by P, and the index power map permutes P. A noncentralizing representative acts by a unit u on the cyclic p-group P. Its action has order prime to p, so u minus one is a unit. Conjugation by P then reaches every lift in that coset.

**Theorem 1.3 (Classification when all Sylow subgroups are cyclic).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], [\operatorname{IsZGroup}\left(G\right)], G \in \mathcal{D} \Leftrightarrow \operatorname{IsCyclic}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup.classD_iff_cyclic_of_zgroup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mihai-Silviu Lazorec (2026). *A set theoretic version of equations on groups*. DOI: [10.1007/s13366-026-00844-y](https://doi.org/10.1007/s13366-026-00844-y). URL: <https://arxiv.org/abs/2603.27026v1>.

*Acknowledgement.* Mathlib contributors (2026). *Finite groups with cyclic Sylow subgroups in Mathlib*. URL: <https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean>.

*Commentary.*

A noncentral normal cyclic Sylow subgroup P gives a failed attainable target consisting of the identity at the positive exponent [G:P]. Put t = [C_G(P):P] and d = [G:C_G(P)]. Summing over quotient cosets gives t times the factor 1 + (d − 1)|P|. This factor is coprime to |P| and exceeds d if P is noncentral. Thus the root count fails to divide |G|. Mersenne divisibility transfers this failure to the singleton set-image count.

The commutator subgroup is cyclic and Hall, and its quotient is cyclic. Its Sylow factors are normal in G. If G belongs to D, they are central by the singleton test, so G is abelian and equals its cyclic abelianization. In a cyclic group each nonempty power fiber is a kernel coset. Every attainable set-image count is the product, over its target elements, of the counts of nonempty subsets of their fibers.

## References

- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup.classD`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup.classD_iff_cyclic_of_zgroup`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup.root_coset_card`
