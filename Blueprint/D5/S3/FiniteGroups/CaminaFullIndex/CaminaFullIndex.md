# Class sizes and centralizer orders

## Abstract

Class-size lcm and the gcd of element centralizer orders.

**Definition 1.1 (Class size lcm).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}][\operatorname{Finite}\operatorname{G}],\operatorname{classSizeLcm}(\operatorname{G})=\operatorname{lcm}(\{\operatorname{card}(\operatorname{conjugatesOf}(\operatorname{x})):\operatorname{x}\in\operatorname{G}\})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.classSizeLcm` (`✓ std3`).

*Citation.* Camina, Alan R.; Camina, Rachel D.; Lewis, Mark L.; Gilabert, Iris; Saunders, Jack (2026). *Groups of full index revisited*. DOI: [10.48550/arXiv.2612.02896](https://doi.org/10.48550/arXiv.2612.02896). URL: <https://arxiv.org/abs/2612.02896v1>.

*Commentary.*

Take the least common multiple of the cardinalities of the conjugacy classes of all elements of G. Repeated occurrences of a class give the same factor.

**Definition 1.2 (Centralizer gcd).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}][\operatorname{Finite}\operatorname{G}],\operatorname{centralizerGcd}(\operatorname{G})=\operatorname{gcd}(\{\operatorname{card}(\operatorname{centralizer}(\operatorname{G},\operatorname{x})):\operatorname{x}\in\operatorname{G}\})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.centralizerGcd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the greatest common divisor of the orders of the singleton centralizers indexed by all elements of G.

**Definition 1.3 (Full index).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}][\operatorname{Finite}\operatorname{G}],\operatorname{FullIndex}(\operatorname{G})\iff\operatorname{classSizeLcm}(\operatorname{G})=\operatorname{card}(\operatorname{G})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.FullIndex` (`✓ std3`).

*Citation.* Camina, Alan R.; Camina, Rachel D.; Lewis, Mark L.; Gilabert, Iris; Saunders, Jack (2026). *Groups of full index revisited*. DOI: [10.48550/arXiv.2612.02896](https://doi.org/10.48550/arXiv.2612.02896). URL: <https://arxiv.org/abs/2612.02896v1>.

*Commentary.*

A finite group has full index when its class size least common multiple equals its order.

**Definition 1.4 (Quasi-central prime).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}](\operatorname{p}:\mathbb{N}),\operatorname{QuasiCentralPrime}(\operatorname{G},\operatorname{p})\iff\operatorname{Prime}(\operatorname{p})\land(\forall\operatorname{x}:\operatorname{G},\operatorname{p}\mid\operatorname{card}(\operatorname{centralizer}(\operatorname{G},\operatorname{x})))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.QuasiCentralPrime` (`✓ std3`).

*Citation.* Camina, Alan R.; Camina, Rachel D.; Lewis, Mark L.; Gilabert, Iris; Saunders, Jack (2026). *Groups of full index revisited*. DOI: [10.48550/arXiv.2612.02896](https://doi.org/10.48550/arXiv.2612.02896). URL: <https://arxiv.org/abs/2612.02896v1>.

*Commentary.*

For a prime p and every x in G, p divides the order of the centralizer of x. The source uses this predicate on groups without centre.

**Theorem 1.5 (Conjugacy preserves centralizer order).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_eq_of_isConj`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_eq_of_isConj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugate elements in a finite group have equal singleton centralizer orders.

**Theorem 1.6 (Class sizes from centralizer orders).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}][\operatorname{Finite}\operatorname{G}],\operatorname{classSizeLcm}(\operatorname{G})=\operatorname{card}(\operatorname{G})/\operatorname{centralizerGcd}(\operatorname{G})$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.classSizeLcm_eq_card_div_centralizerGcd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The class size least common multiple equals the group order divided by the centralizer gcd. Each class size is the quotient of the group order by its centralizer order.

**Theorem 1.7 (Common divisors).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.dvd_centralizerGcd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.dvd_centralizerGcd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A natural number divides the centralizer gcd exactly when it divides every centralizer order.

**Theorem 1.8 (Centralizer gcd from class sizes).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}][\operatorname{Finite}\operatorname{G}],\operatorname{card}(\operatorname{G})/\operatorname{classSizeLcm}(\operatorname{G})=\operatorname{centralizerGcd}(\operatorname{G})$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_div_classSizeLcm_eq_centralizerGcd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The group order divided by its class size least common multiple equals the centralizer gcd.

**Theorem 1.9 (Obstruction from an odd quasi-central prime).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.not_fullIndex_or_only_two_of_odd_prime`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.not_fullIndex_or_only_two_of_odd_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a prime other than 2 divides every centralizer order, full index fails and the alternative requiring nonsimplicity with unique quasi-central prime 2 also fails.

**Theorem 1.10 (Two centralizers determine the gcd).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.centralizerGcd_eq_of_two_witnesses`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.centralizerGcd_eq_of_two_witnesses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If d divides every centralizer order and is the gcd of the centralizer orders of u and z, then d is the centralizer gcd of G.

**Theorem 1.11 (Centralizers outside the base group).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.prime_dvd_card_centralizer_of_right_ne_one`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.prime_dvd_card_centralizer_of_right_ne_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the finite right factor has prime order p, an element with nonidentity projection to that factor has centralizer order divisible by p.

**Theorem 1.12 (Centralizer order in a finite semidirect product).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centralizer order of a base element is the product of its centralizer order in the base and the order of the image of its centralizer under the projection to the right factor.

**Theorem 1.13 (Trivial centralizer projection).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl_of_no_outer_conjugacy`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl_of_no_outer_conjugacy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If no nonidentity element of the right factor takes a base element into its conjugacy class, its ambient centralizer has the same order as its base centralizer.

**Theorem 1.14 (Surjective centralizer projection).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl_of_all_outer_conjugacy`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl_of_all_outer_conjugacy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every element of the right factor takes a base element into its conjugacy class, its ambient centralizer order is its base centralizer order times the order of the right factor.

## References

- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.FullIndex`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.QuasiCentralPrime`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_eq_of_isConj`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl_of_all_outer_conjugacy`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_centralizer_inl_of_no_outer_conjugacy`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.card_div_classSizeLcm_eq_centralizerGcd`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.centralizerGcd`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.centralizerGcd_eq_of_two_witnesses`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.classSizeLcm`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.classSizeLcm_eq_card_div_centralizerGcd`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.dvd_centralizerGcd_iff`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.not_fullIndex_or_only_two_of_odd_prime`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex.prime_dvd_card_centralizer_of_right_ne_one`
