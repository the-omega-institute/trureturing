# Divergent orbits of random up-down maps

## Abstract

Above the Bernoulli drift threshold, the up-down map almost surely has a divergent orbit.

**Definition 1.1 (Positive vertices).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.Positive`

*Formalization.* `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.Positive` (`✓ std3`).

*Citation.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

The graph has one vertex for each positive integer.

**Definition 1.2 (Independent labels).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.siteLaw`

*Formalization.* `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.siteLaw` (`✓ std3`).

*Citation.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

For p in the closed unit interval, take the product over all positive vertices of the Bernoulli law on Booleans with mass p at true. The random set consists of the vertices labeled true.

**Definition 1.3 (The up-down map).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.positiveSiteMap`

*Formalization.* `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.positiveSiteMap` (`✓ std3`).

*Citation.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Restrict the set map to the positive integers. At x it takes the ceiling of 3x/2 if x is labeled true and the ceiling of x/2 otherwise. Both steps preserve positivity.

**Theorem 1.4 (Divergence probability from a large start).**

$$\forall p \in I,\; \frac{\operatorname{log}\left(2\right)}{\operatorname{log}\left(3\right)} < \operatorname{val}\left(p\right) \Rightarrow \operatorname{Tendsto}\left(\lambda (x: \mathbb{N}) \mapsto (\operatorname{siteLaw}\left(p\right)\left(\{s: P \to Bool \mid \operatorname{Tendsto}\left(\lambda (n: \mathbb{N}) \mapsto (\operatorname{val}\left(\operatorname{iterate}\left(\operatorname{positiveSiteMap}\left(s\right), n, \operatorname{succVertex}\left(x\right)\right)\right)), \operatorname{atTop}, \operatorname{atTop}\right)\}\right)), \operatorname{atTop}, \operatorname{nhds}\left(1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.divergence_probability_tendsto_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Fix p strictly above log base 3 of 2 in the closed unit interval. For each deterministic positive start x + 1, consider the probability that the orbit tends to infinity. This probability tends to one as x tends to infinity. Here I is the closed unit interval, P is the positive integers, succVertex(x) is x + 1 as a member of P, and val takes the underlying number of a subtype element.

The first repeated vertex has the same distribution of stopping words as in the model with a fresh independent label at each step. Each first-repeat word tests distinct vertices, so its site and time cylinders have equal probability.

For a block of length n with a up steps and initial vertex y, multiplying the endpoint by 2 to the power n gives 3 to the power a times y plus a nonnegative remainder at most 3 to the power n minus 2 to the power n. A return requires negative log gain and y below 3 to the power n. Positive drift gives a contracting exponential moment. A geometric bound controls the failure of a growing prefix envelope, and on that envelope the required return length grows with the starting vertex and the block position. Summing the return bounds gives a probability tending to zero. An orbit of distinct natural numbers tends to infinity.

**Theorem 1.5 (Almost-sure existence of a divergent orbit).**

$$\forall p \in I,\; \frac{\operatorname{log}\left(2\right)}{\operatorname{log}\left(3\right)} < \operatorname{val}\left(p\right) \Rightarrow \operatorname{siteLaw}\left(p\right)\left(\{s: P \to Bool \mid \exists x \in P,\; \operatorname{Tendsto}\left(\lambda (n: \mathbb{N}) \mapsto (\operatorname{val}\left(\operatorname{iterate}\left(\operatorname{positiveSiteMap}\left(s\right), n, x\right)\right)), \operatorname{atTop}, \operatorname{atTop}\right)\}\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.result` (`✓ std3`). ∎

*Resolves.* `Problems/vasilyev-2026-random-divergence-question-7-8` (proved) by `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilyev-2026-random-divergence-question-7-8","declaration_gid":"D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Question 7.8 asks whether the random sets of Proposition 3.9(b) with p strictly above log base 3 of 2 almost surely give a map with a divergent orbit from some positive integer. Proposition 3.9(b) specifies p in the open unit interval. The theorem also includes p = 1.

The existence event contains the divergence event from each deterministic positive start. Its probability is therefore at least the limit of those individual probabilities, which is one.

## References

- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.Positive`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.divergence_probability_tendsto_one`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.positiveSiteMap`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.result`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence.siteLaw`
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevForceDivergenceRefutation](VasilyevForceDivergenceRefutation.md)
