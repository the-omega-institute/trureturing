# Memory and worst-case redundancy in finite-time information engines

## Abstract

A fixed finite cascade answers the finite-time memory question affirmatively.

Merhav asks after equation (7.12) whether memory can reduce redundancy. Use the finite-time aligned model. For each alphabet size d ≥ 2 and positive integers p and q, put m = qp. Write H for the empirical entropy of aligned p-blocks and S for the sum of exp(−q H(b)) over individual segments b.

Write Improvement(d,p,q) for the existence of a positive finite memory budget, a nonempty finite cascade of stages whose positive memory sizes have product at most that budget, an initial joint memory law and a margin ε > 0. Each stage acts on the current segment and its own memory coordinate for a fixed nonnegative time t. Its generator Q has nonnegative off-diagonal rates, zero row sums and detailed balance with weights exp(−E). Its transition kernel exp(tQ) preserves all other memory coordinates.

All these choices precede J ≥ 1 and the deterministic tape of J segments. Run the stages in order on each segment and carry memory to the next. Let W be the expected sum of outgoing minus incoming energies in units of kT. Replacing a segment pays nothing. The required bound on every tape is log(d) − H/p − W/(mJ) ≤ log(S)/m − ε.

**Theorem 1.1 (A fixed finite-time cascade beats the benchmark).**

$$\forall d \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall q \in \mathbb{N},\; 2 \le d \Rightarrow \left(0 < p \Rightarrow \left(0 < q \Rightarrow Improvement\left(d, p, q\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitAnswer.positive_answer` (`✓ std3`). ∎

*Resolves.* `Problems/merhav-2026-memory-redundancy` (proved) by `D5/S3/StatisticalMechanics/OneBitAnswer.positive_answer`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"merhav-2026-memory-redundancy","declaration_gid":"D5/S3/StatisticalMechanics/OneBitAnswer.positive_answer","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

OneBitEngine.two_states_work supplies the construction. The first stage retains a bit initially set to false. The remaining refresh stages have singleton memories. Finite-time conditional drift and telescoping memory penalties give a majority-class gain. Empirical entropy slack covers minority losses. The majority label enters only the proof.

Choose budget two and n + 1 stages. OneBitEngine.memorySize_pos and OneBitEngine.memorySize_prod establish the size constraints. Each generator supplies its energies, rates and detailed-balance conditions. The construction supplies nonnegative times, a normalized initial law and the uniform positive margin.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitAnswer.positive_answer`
- Dependency: [D5/S3/StatisticalMechanics/OneBitEngine](OneBitEngine.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitImprovement](OneBitImprovement.md)
