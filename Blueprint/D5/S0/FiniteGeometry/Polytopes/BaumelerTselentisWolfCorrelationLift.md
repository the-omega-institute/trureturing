# Weak and definite causal correlations

## Abstract

The literal graph-facet lift excludes a causal single-arc law.

**Definition 1.1 (The equality asked in Section 6).**

$$\operatorname{claim}\iff (\forall n: \mathbb{N}, 2\leq n\implies \operatorname{causal}\left(n\right)=\operatorname{literallyWeak}\left(n\right))$$

*Formalization.* `D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.claim` (`✓ std3`).

*Citation.* Ämin Baumeler; Eleftherios-Ermis Tselentis; Stefan Wolf (2025). *Graphical Tests of Causality*. DOI: [10.1016/j.jlamp.2026.101133](https://doi.org/10.1016/j.jlamp.2026.101133). URL: <https://arxiv.org/abs/2511.22552v1>.

*Commentary.*

Each ordered pair of distinct parties is a public sender–receiver label. The two real entries per arc give the probability of output zero for the two possible inputs. Output one has complementary probability.

Definition 7, Eq. (37), uses a probability distribution on first parties. On each arc the output law is a mixture of an input-independent law and an input-indexed law, with first weight shared by all arcs with that receiver.

The weak set is the probability box intersected with every signed lift of every facet inequality of the Definition 13 graph polytope. Validity, a nonzero normal, a nonempty tight face and codimension one specify the graph facets. The graph set has lower bounds, upper bounds for at least three parties, and every kefalopoda inequality.

**Theorem 1.2 (A two-party counterexample).**

$$\neg (\forall n: \mathbb{N}, 2\leq n\implies \operatorname{causal}\left(n\right)=\operatorname{literallyWeak}\left(n\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.result` (`✓ std3`). ∎

*Resolves.* `Problems/baumeler-tselentis-wolf-2025-correlation-lift` (refuted) by `D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"baumeler-tselentis-wolf-2025-correlation-lift","declaration_gid":"D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ämin Baumeler; Eleftherios-Ermis Tselentis; Stefan Wolf (2025). *Graphical Tests of Causality*. DOI: [10.1016/j.jlamp.2026.101133](https://doi.org/10.1016/j.jlamp.2026.101133). URL: <https://arxiv.org/abs/2511.22552v1>.

*Commentary.*

For each arc, the origin and the unit vectors on the other arcs span the zero-coordinate hyperplane and lie in the tight face of its lower bound. In the two-party witness, party zero is first and the probability of output zero on its outgoing arc is one at input zero and zero at input one. All other probabilities of output zero vanish. A negative sign on the selected arc lifts the lower bound to the impossible inequality 1 ≤ 0.

## References

- Truth anchor: `D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.claim`
- Truth anchor: `D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.result`
- Dependency: [D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfSourceDigraphPolytope](BaumelerTselentisWolfSourceDigraphPolytope.md)
