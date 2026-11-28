# Work capacity and fixed finite-time information engines

## Abstract

A fixed finite-time engine falls short of capacity on every constant tape.

**Definition 1.1 (Capacity at a fixed positive resource pair).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.classCapacity`

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.classCapacity` (`✓ std3`).

*Citation.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

At block length m and memory budget s, each engine has finitely many stages and a product memory size at most s. For the first J aligned blocks, take the supremum of expected work in units of kT per input symbol over the entire class. Then take the liminf as J tends to infinity. The engine in the prefixwise supremum can depend on the tape and J.

**Definition 1.2 (Work capacity).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.capacity`

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.capacity` (`✓ std3`).

*Citation.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Take the supremum of the fixed-resource capacities over all positive block lengths and memory budgets. Both suprema and the liminf are taken in the extended reals. This is Definition 1 with N equal to m times J.

**Definition 1.3 (A single engine for every deterministic tape).**

$$\exists A:\operatorname{Type} [\operatorname{Fintype}\left(A\right)] [\operatorname{DecidableEq}\left(A\right)] [\operatorname{Nonempty}\left(A\right)], 1<\operatorname{Fintype.card}\left(A\right) \land (\exists m,s:\{n:\mathbb{N} \mid 0<n\}, \exists E:\operatorname{EngineClass}\left(A, m, s\right), \forall x:\mathbb{N} \to A, \operatorname{Filter.liminf}\left((J \mapsto (\operatorname{E.val.workRate}\left(x, J\right):\operatorname{EReal})), \operatorname{Filter.atTop}\right)=\operatorname{capacity}\left(x\right))$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

There exists a finite alphabet of size at least two, a positive block length and memory budget, and one finite-time engine in that class whose work-rate liminf equals work capacity for every deterministic one-sided tape on the alphabet. The engine and its normalized joint initial memory law are fixed before the tape and prefix length.

**Theorem 1.4 (A fixed finite-time engine has a strict work-rate gap).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Take any positive block length and finite alphabet with at least two symbols. Each stage has its own nonempty finite memory, a finite Gibbs-balanced generator at fixed dimensionless energies, and a nonnegative interaction time. The row kernel is its matrix exponential and each stage preserves all inactive memory coordinates. The reversible half-time kernel gives a uniform full-time diagonal floor equal to the minimum normalized Gibbs probability of the stage. For any initial joint memory law and deterministic one-sided tape, the limsup of mean extracted work per symbol in units of kT is strictly below the log alphabet size. The strict ceiling depends on the engine.

**Theorem 1.5 (The constant tape has full work capacity).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.constant_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.constant_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For each letter of a finite alphabet of size q at least two, the constant tape has dimensionless work capacity log q. For fixed block length and memory budget, Definition 1 takes the liminf of the prefixwise supremum over finite-time engines. The outer supremum ranges over positive block lengths and memory budgets. The finite path bound limits the prefixwise supremum by log q plus log of the memory budget divided by the number of input symbols.

The lower bound uses one stage with singleton memory. The reset generator to the normalized Gibbs law has a finite-time kernel that mixes the identity with a Gibbs draw. Assign energy zero to the constant block and energy m times c to every other block, where c lies strictly between zero and log q. For any finite reset time, the equilibrium mass of the constant block can be made smaller than the residual identity weight by increasing m. Since every segment starts at the same block, the exact normalized mean work is the energy per symbol times the finite-time probability of leaving that block. Varying c, time and block length makes these rates approach log q.

**Theorem 1.6 (No fixed finite-time engine attains capacity on every tape).**

$$\neg (\exists A:\operatorname{Type} [\operatorname{Fintype}\left(A\right)] [\operatorname{DecidableEq}\left(A\right)] [\operatorname{Nonempty}\left(A\right)], 1<\operatorname{Fintype.card}\left(A\right) \land (\exists m,s:\{n:\mathbb{N} \mid 0<n\}, \exists E:\operatorname{EngineClass}\left(A, m, s\right), \forall x:\mathbb{N} \to A, \operatorname{Filter.liminf}\left((J \mapsto (\operatorname{E.val.workRate}\left(x, J\right):\operatorname{EReal})), \operatorname{Filter.atTop}\right)=\operatorname{capacity}\left(x\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

This is the negation of the Section 9 existential for finite alphabets of size at least two, positive segment lengths and positive memory budgets. On any constant tape, the fixed-engine liminf is at most its limsup, which is strictly below log q. That tape has capacity log q.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.capacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.classCapacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.constant_capacity`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result`
- Dependency: [D5/S3/StatisticalMechanics/FiniteStateWorkPathBound](FiniteStateWorkPathBound.md)
