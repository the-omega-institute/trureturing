# Das Problem 7.1 Sufficiency

## Abstract

Every positive order admitting a nonnilpotent finite group admits a noncyclic finite group with property D.

**Theorem 1.1 (The two-prime Sylow argument).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_congruence_of_biprimary`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_congruence_of_biprimary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonathan Pakianathan; Krishnan Shankar (2000). *Nilpotent Numbers*. DOI: [10.1080/00029890.2000.12005248](https://doi.org/10.1080/00029890.2000.12005248). URL: <https://www.math.ou.edu/~shankar/papers/nil2.pdf>.

*Commentary.*

A nonnormal Sylow subgroup in a group of order supported on two primes has a Sylow count that is a positive power of the other prime. That count is congruent to one modulo the Sylow prime.

**Theorem 1.2 (The witness at the full order).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_witness_of_congruence`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_witness_of_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least positive residue exponent divides the congruence exponent. Euclidean division of the full p-valuation by the least exponent gives k and r. Removing both prime powers leaves an unrestricted coprime factor.

**Theorem 1.3 (The nilpotent-number implication).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.pakianathan_shankar_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.pakianathan_shankar_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonathan Pakianathan; Krishnan Shankar (2000). *Nilpotent Numbers*. DOI: [10.1080/00029890.2000.12005248](https://doi.org/10.1080/00029890.2000.12005248). URL: <https://www.math.ou.edu/~shankar/papers/nil2.pdf>.

*Commentary.*

Pakianathan and Shankar use the biprimary conclusion of Schmidt’s theorem on a minimal counterexample. Here induction makes both proper subgroups and smaller quotients nilpotent. A proper nontrivial normal subgroup gives a normal p-subgroup and then a normal Sylow subgroup. A nonnormal Sylow subgroup at another prime forces the quotient by the normal Sylow subgroup to have prime-power order.

**Theorem 1.4 (Sufficiency for every positive order).**

$$\forall n\in\mathbb{N}, 0<n\Rightarrow(\exists H:\operatorname{FiniteGroup}, Nat.\operatorname{card}(H.\operatorname{Carrier})=n\land\neg Group.\operatorname{IsNilpotent}(H.\operatorname{Carrier}))\Rightarrow(\exists G:\operatorname{FiniteGroup}, Nat.\operatorname{card}(G.\operatorname{Carrier})=n\land\neg\operatorname{IsCyclic}(G.\operatorname{Carrier})\land(\forall U,V:\operatorname{Subgroup}(G.\operatorname{Carrier}), U.\operatorname{Normal}\Rightarrow V.\operatorname{Normal}\Rightarrow Nat.\operatorname{card}(U)=Nat.\operatorname{card}(V)\Rightarrow U=V))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.das_problem_7_1_sufficiency` (`✓ std3`). ∎

*Resolves.* `Problems/das-2026-property-d-sufficiency` (proved) by `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.das_problem_7_1_sufficiency`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"das-2026-property-d-sufficiency","declaration_gid":"D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.das_problem_7_1_sufficiency","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

For any positive n, a finite nonnilpotent group of order n supplies the prime congruence. The construction gives a finite noncyclic group of that same order whose normal subgroups are uniquely determined by their orders.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.das_problem_7_1_sufficiency`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.pakianathan_shankar_bridge`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_congruence_of_biprimary`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_witness_of_congruence`
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/MinimalNonnilpotent](MinimalNonnilpotent.md)
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/Sufficiency](Sufficiency.md)
