# Sinks and sources can lose endpoint status

## Abstract

A binary matrix submonoid and its opposite refute endpoint preservation.

**Definition 1.1 (One-sided zero divisors).**

$$\forall (S: \operatorname{Type}) [\operatorname{Mul}\left(S\right)] [\operatorname{Zero}\left(S\right)], \forall x: S, \operatorname{zeroDivisor}\left(x\right) \iff \exists w: S, w \ne 0 \land (x \cdot w = 0 \lor w \cdot x = 0)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.zeroDivisor` (`✓ std3`).

*Citation.* Rasie Mekera, Defne Somer, and Didem Yeşil (2026). *Annihilator Digraphs and Extended Zero-Divisor Digraphs of Semigroups and Rings*. DOI: [10.48550/arXiv.2608.09243](https://doi.org/10.48550/arXiv.2608.09243). URL: <https://arxiv.org/html/2608.09243v2#S7.p2.1>.

*Commentary.*

A zero divisor has a nonzero annihilator on at least one side. In a nontrivial semigroup with zero, zero itself belongs to this set.

**Definition 1.2 (The ordinary zero-divisor digraph).**

$$\forall (S: \operatorname{Type}) [\operatorname{Mul}\left(S\right)] [\operatorname{Zero}\left(S\right)], \forall x y: S, \operatorname{gammaArc}\left(x, y\right) \iff \operatorname{vertex}\left(x\right) \land \operatorname{vertex}\left(y\right) \land x \ne y \land x \cdot y = 0$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.gammaArc` (`✓ std3`).

*Citation.* Rasie Mekera, Defne Somer, and Didem Yeşil (2026). *Annihilator Digraphs and Extended Zero-Divisor Digraphs of Semigroups and Rings*. DOI: [10.48550/arXiv.2608.09243](https://doi.org/10.48550/arXiv.2608.09243). URL: <https://arxiv.org/html/2608.09243v2#S7.p2.1>.

*Commentary.*

A vertex is a nonzero zero divisor. An ordinary arc uses distinct vertices and the ordered product of its tail and head.

**Definition 1.3 (Sinks).**

$$\forall (S: \operatorname{Type}), \forall E: S \to S \to \operatorname{Prop}, \forall x: S, \operatorname{isSink}\left(E, x\right) \iff (\forall y: S, \neg E\left(x, y\right)) \land (\exists y: S, E\left(y, x\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.isSink` (`✓ std3`).

*Citation.* Rasie Mekera, Defne Somer, and Didem Yeşil (2026). *Annihilator Digraphs and Extended Zero-Divisor Digraphs of Semigroups and Rings*. DOI: [10.48550/arXiv.2608.09243](https://doi.org/10.48550/arXiv.2608.09243). URL: <https://arxiv.org/html/2608.09243v2#S7.p2.1>.

*Commentary.*

A sink has no outgoing arc and has at least one incoming arc.

**Definition 1.4 (Sources).**

$$\forall (S: \operatorname{Type}), \forall E: S \to S \to \operatorname{Prop}, \forall x: S, \operatorname{isSource}\left(E, x\right) \iff (\forall y: S, \neg E\left(y, x\right)) \land (\exists y: S, E\left(x, y\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.isSource` (`✓ std3`).

*Citation.* Rasie Mekera, Defne Somer, and Didem Yeşil (2026). *Annihilator Digraphs and Extended Zero-Divisor Digraphs of Semigroups and Rings*. DOI: [10.48550/arXiv.2608.09243](https://doi.org/10.48550/arXiv.2608.09243). URL: <https://arxiv.org/html/2608.09243v2#S7.p2.1>.

*Commentary.*

A source has no incoming arc and has at least one outgoing arc.

**Definition 1.5 (The Section 7 preservation assertion).**

$$\operatorname{claim} \iff \forall (S: \operatorname{Type}_{0}) [\operatorname{SemigroupWithZero}\left(S\right)], (\exists z: S, \neg \operatorname{zeroDivisor}\left(z\right)) \to \forall x: S, (\operatorname{isSink}\left(\operatorname{gammaArc}, x\right) \lor \operatorname{isSource}\left(\operatorname{gammaArc}, x\right)) \to (\operatorname{isSink}\left(\operatorname{arc}, x\right) \lor \operatorname{isSource}\left(\operatorname{arc}, x\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.claim` (`✓ std3`).

*Citation.* Rasie Mekera, Defne Somer, and Didem Yeşil (2026). *Annihilator Digraphs and Extended Zero-Divisor Digraphs of Semigroups and Rings*. DOI: [10.48550/arXiv.2608.09243](https://doi.org/10.48550/arXiv.2608.09243). URL: <https://arxiv.org/html/2608.09243v2#S7.p2.1>.

*Commentary.*

The carrier ranges over semigroups with absorbing zero in Type 0. Some element must have no nonzero annihilator on either side. Each sink or source of the ordinary digraph must be a sink or source of the annihilator digraph. Here arc is the ordered relation of Definition 4.1, with witnesses in the carrier.

**Theorem 1.6 (Both kinds of endpoint can fail to persist).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mekera-somer-yesil-endpoint-preservation` (refuted) by `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mekera-somer-yesil-endpoint-preservation","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rasie Mekera, Defne Somer, and Didem Yeşil (2026). *Annihilator Digraphs and Extended Zero-Divisor Digraphs of Semigroups and Rings*. DOI: [10.48550/arXiv.2608.09243](https://doi.org/10.48550/arXiv.2608.09243). URL: <https://arxiv.org/html/2608.09243v2#S7.p2.1>.

*Commentary.*

In the three-by-three matrices over the binary field, the submonoid consists of zero, the identity, x = E11 + E22, y = E23 + E33, t = E11 + E13, a = E23, b = E13 and c = E11. These eight matrices are distinct and multiplication closes on them. The identity has no nonzero annihilator. The six other nonzero matrices are exactly the digraph vertices.

The product yx is zero, while x times any nonzero element is nonzero. Thus x is a sink in the ordinary digraph. The identity witnesses the annihilator arc from y to x. The reverse arc has left witness t, since xy = a, ta = 0, tx = c and ty = b, with c and b nonzero. Both incident directions therefore occur at x in the annihilator digraph.

Passing to the opposite submonoid preserves vertices and reverses both arc relations. In the annihilator digraph a left witness becomes a right witness and conversely. The same x is a source of the opposite ordinary digraph and has arcs in both directions in its annihilator digraph.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.gammaArc`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.isSink`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.isSource`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.zeroDivisor`
- Dependency: [D5/S0/Certificates/Algebra/MekeraNilpotentAdjacencyRefutation](../../../../S0/Certificates/Algebra/MekeraNilpotentAdjacencyRefutation.md)
