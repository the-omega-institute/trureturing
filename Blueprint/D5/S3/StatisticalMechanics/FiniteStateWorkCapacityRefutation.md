# Work capacity and fixed finite-time information engines

## Abstract

A fixed finite-time engine falls short of capacity on every constant tape.

**Definition 1.1 (Ordered finite-time stages).**

$$\operatorname{finiteTimeStages}\left(S, G, \tau\right) = [\operatorname{lift}\left(\operatorname{ratchet}\left(G_{r}, \tau_{r}\right), \operatorname{split}_{r}\right) \mid r \in \operatorname{Fin}\left(L\right)]$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTimeStages` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a finite, decidable, nonempty alphabet A and block length m, each stage r has a finite, decidable, nonempty memory S(r), a generator Gᵣ on blocks paired with that memory, and a real time τᵣ ≥ 0. The list is in increasing stage order. The split pairs the block and active memory and groups the inactive memories. The lift leaves each inactive memory coordinate fixed.

**Definition 1.2 (Aligned input blocks).**

$$\operatorname{alignedBlocks}\left(x, m, J\right) = [(j \mapsto x\left(m \cdot i + j\right)) \mid i \in \operatorname{Fin}\left(J\right)]$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.alignedBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Given a deterministic tape x from the naturals to A, the list contains the first J blocks in increasing index i. Each block is a function of j in Fin m. The formula uses the natural-number values of i and j.

**Definition 1.3 (Finite-time engine and initialization).**

$$\begin{aligned}L: \mathbb{N},\quad S: \operatorname{Fin}\left(L\right) \to \operatorname{Type}_{u}\\G_{r}: \operatorname{Generator}\left((\operatorname{Fin}\left(m\right) \to A) \times S\left(r\right)\right),\quad \tau_{r}: \mathbb{R},\quad 0 \le \tau_{r}\\\mu: \prod_{r: \operatorname{Fin}\left(L\right)} S\left(r\right) \to \mathbb{R},\quad 0 \le \mu\left(u\right),\quad \sum_{u} \mu\left(u\right) = 1\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.Engine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The alphabet is finite with decidable equality and the block length is m. The stage count is L. Each memory S(r) is finite, has decidable equality and is nonempty. Its universe is the same as the alphabet's. Times are nonnegative at every stage. The joint law μ is nonnegative at every joint memory state u and sums to one over all joint states.

**Definition 1.4 (Engine class with bounded joint memory).**

$$\operatorname{EngineClass}\left(A, m, s\right) = \{E: \operatorname{Engine}\left(A, m\right) \mid \operatorname{Fintype.card}\left(\prod_{r: \operatorname{Fin}\left(E.\operatorname{stageCount}\right)} E.\operatorname{memory}\left(r\right)\right) \le s\}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.EngineClass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

This is the subtype of engines with joint memory cardinality at most s. For the finite memories, the cardinality of the dependent product is the product of the stage memory sizes.

**Definition 1.5 (Dimensionless mean work per input symbol).**

$$\operatorname{workRate}\left(E, x, J\right) = \frac{\operatorname{meanWork}\left(\operatorname{map}\left(\operatorname{Ratchet.toCycle}, \operatorname{finiteTimeStages}\left(E.\operatorname{memory}, E.\operatorname{generator}, E.\operatorname{time}\right)\right), \operatorname{alignedBlocks}\left(x, m, J\right), (j \mapsto a), E.\operatorname{initial}\right)}{m \cdot J}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.workRate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a nonempty finite decidable alphabet, a is a chosen letter of A. The initial block is the constant block a, which is overwritten by the first load. The stage times come with the engine's nonnegativity proofs. The denominator uses the real coercions of m and J. The source work rate uses positive aligned prefixes.

**Definition 1.6 (Capacity at a fixed resource pair).**

$$\operatorname{classCapacity}\left(x, m, s\right) = \operatorname{Filter.liminf}\left((J \mapsto \operatorname{sup}_{E: \operatorname{EngineClass}\left(A, m, s\right)} (\operatorname{E.val.workRate}\left(x, J\right):\operatorname{EReal})), \operatorname{Filter.atTop}\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.classCapacity` (`✓ std3`).

*Citation.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

At block length m and memory budget s, each engine has finitely many stages and a product memory size at most s. For the first J aligned blocks, take the supremum of expected work in units of kT per input symbol over the entire class. Then take the liminf as J tends to infinity. The engine in the prefixwise supremum can depend on the tape and J.

**Definition 1.7 (Work capacity).**

$$\operatorname{capacity}\left(x\right) = \operatorname{sup}_{m,s: \{n:\mathbb{N} \mid 0<n\}} \operatorname{classCapacity}\left(x, m, s\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.capacity` (`✓ std3`).

*Citation.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Take the supremum of the fixed-resource capacities over all positive block lengths and memory budgets. Both suprema and the liminf are taken in the extended reals. This is Definition 1 with N equal to m times J.

**Definition 1.8 (Fixed-engine attainment for one alphabet).**

$$\operatorname{AttainsCapacity}\left(A\right) = \exists m,s:\{n:\mathbb{N} \mid 0<n\}, \exists E:\operatorname{EngineClass}\left(A, m, s\right), \forall x:\mathbb{N} \to A, \operatorname{Filter.liminf}\left((J \mapsto (\operatorname{E.val.workRate}\left(x, J\right):\operatorname{EReal})), \operatorname{Filter.atTop}\right)=\operatorname{capacity}\left(x\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.AttainsCapacity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Fix a finite, decidable, nonempty alphabet A. Choose positive m and s and one engine in that class before quantifying over deterministic tapes. The work-rate liminf is taken in the extended reals.

**Definition 1.9 (A single engine for every deterministic tape).**

$$\exists A:\operatorname{Type} [\operatorname{Fintype}\left(A\right)] [\operatorname{DecidableEq}\left(A\right)] [\operatorname{Nonempty}\left(A\right)], 1<\operatorname{Fintype.card}\left(A\right) \land (\exists m,s:\{n:\mathbb{N} \mid 0<n\}, \exists E:\operatorname{EngineClass}\left(A, m, s\right), \forall x:\mathbb{N} \to A, \operatorname{Filter.liminf}\left((J \mapsto (\operatorname{E.val.workRate}\left(x, J\right):\operatorname{EReal})), \operatorname{Filter.atTop}\right)=\operatorname{capacity}\left(x\right))$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

There exists a universe-zero finite alphabet of size at least two, a positive block length and memory budget, and one finite-time engine in that class whose work-rate liminf equals work capacity for every deterministic one-sided tape on the alphabet. The engine and its normalized joint initial memory law are fixed before the tape and prefix length.

**Theorem 1.10 (A fixed finite-time engine has a strict work-rate gap).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Take any positive block length and finite alphabet with at least two symbols. Each stage has its own nonempty finite memory, a finite Gibbs-balanced generator at fixed dimensionless energies, and a nonnegative interaction time. The row kernel is its matrix exponential and each stage preserves all inactive memory coordinates. The reversible half-time kernel gives a uniform full-time diagonal floor equal to the minimum normalized Gibbs probability of the stage. For any initial joint memory law and deterministic one-sided tape, the limsup of mean extracted work per symbol in units of kT is strictly below the log alphabet size. The strict ceiling depends on the engine.

**Theorem 1.11 (The constant tape has full work capacity).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.constant_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.constant_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For each letter of a finite alphabet of size q at least two, the constant tape has dimensionless work capacity log q. For fixed block length and memory budget, Definition 1 takes the liminf of the prefixwise supremum over finite-time engines. The outer supremum ranges over positive block lengths and memory budgets. The finite path bound limits the prefixwise supremum by log q plus log of the memory budget divided by the number of input symbols.

The lower bound uses one stage with singleton memory. The reset generator to the normalized Gibbs law has a finite-time kernel that mixes the identity with a Gibbs draw. Assign energy zero to the constant block and energy m times c to every other block, where c lies strictly between zero and log q. For any finite reset time, the equilibrium mass of the constant block can be made smaller than the residual identity weight by increasing m. Since every segment starts at the same block, the exact normalized mean work is the energy per symbol times the finite-time probability of leaving that block. Varying c, time and block length makes these rates approach log q.

**Theorem 1.12 (No fixed finite-time engine attains capacity on every tape).**

$$\neg (\exists A:\operatorname{Type} [\operatorname{Fintype}\left(A\right)] [\operatorname{DecidableEq}\left(A\right)] [\operatorname{Nonempty}\left(A\right)], 1<\operatorname{Fintype.card}\left(A\right) \land (\exists m,s:\{n:\mathbb{N} \mid 0<n\}, \exists E:\operatorname{EngineClass}\left(A, m, s\right), \forall x:\mathbb{N} \to A, \operatorname{Filter.liminf}\left((J \mapsto (\operatorname{E.val.workRate}\left(x, J\right):\operatorname{EReal})), \operatorname{Filter.atTop}\right)=\operatorname{capacity}\left(x\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/merhav-2026-fixed-engine-capacity` (refuted) by `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"merhav-2026-fixed-engine-capacity","declaration_gid":"D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

This is the negation of the Section 9 existential for finite alphabets of size at least two, positive segment lengths and positive memory budgets. On any constant tape, the fixed-engine liminf is at most its limsup, which is strictly below log q. That tape has capacity log q.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.AttainsCapacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.Engine`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.EngineClass`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.alignedBlocks`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.capacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.classCapacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.constant_capacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTimeStages`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.workRate`
- Dependency: [D5/S3/StatisticalMechanics/FiniteStateWorkPathBound](FiniteStateWorkPathBound.md)
