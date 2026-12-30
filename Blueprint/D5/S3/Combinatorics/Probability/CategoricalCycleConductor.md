# Sharp bounded-coin conductor of literal cycle margins

## Abstract

CategoricalCycleConductor

The classical Frobenius formula is not a new result. Here bounded matching counts on each actual cycle impose a finite rectangle constraint; an unrestricted representation alone does not suffice. The bounded rectangle theorem, actual two-cycle marginal equivalence, universal conductor upper bound and sharp last-hole target are the Lean claims. The wider connected cactus reduction, all-positive reference construction, unit-coefficient exceptional scale law and actual controlled-meet interpretation are written-level results.

**Theorem 1.1 (Exact central interval in a bounded coprime coin rectangle).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.bounded_coin_middle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.bounded_coin_middle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive coprime generators, caps at least the opposite generator minus one, and an integral target at least the classical conductor from either end of the rectangle, there exists a nonnegative integer representation respecting both caps. Least-residue witnesses from the two ends and one Euclidean progression step give the construction.

**Definition 1.2 (One actual alternating cycle carrier).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.LocalCell`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.LocalCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Specializes the protected FixedAlphabetMarkov literal cycle carrier to one cycle.

**Definition 1.3 (Two cycle half-length indices).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.sizes`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.sizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Chooses the natural index for each of two cycles; their actual half-lengths are the corresponding indices plus one.

**Definition 1.4 (Actual two-cycle hidden cell carrier).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.Cells`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.Cells` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The dependent sum of the two literal cycle carriers allows different half-lengths.

**Definition 1.5 (Actual bipartite cycle owner labels).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.Vertices`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.Vertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cycle-indexed categorical labels on each of the two bipartite sides.

**Definition 1.6 (Actual first categorical owner).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerFirst`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerFirst` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Uses the protected first cycle owner, retaining the cycle index.

**Definition 1.7 (Actual second categorical owner).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerSecond`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerSecond` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Uses the protected second cycle owner, retaining the cycle index.

**Definition 1.8 (Shared binary categorical owner).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerBinary`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerBinary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Assigns the same named/default categories to the two alternating matching signs in both cycles.

**Definition 1.9 (Actual bounded uniform cycle marginal target).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.target`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Prescribes all first and second vertex margins, uniformly within each respective cycle, and the shared named binary margin.

**Definition 1.10 (A constant alternating matching count).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.localTable`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.localTable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Constructs the signed matching count t on one side and the complementary count m minus t on the other.

**Theorem 1.11 (Exact uniform vertex margins of the alternating count).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.table_uniform`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.table_uniform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two literal vertex margin families of a constant alternating count both equal the prescribed local total. This existing result is exposed for reuse on arbitrary dependent sums of cycles.

**Theorem 1.12 (Uniform vertex margins force a unique alternating parameter).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.local_uniform_repr`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.local_uniform_repr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected cyclic-constant theorem determines the entire local table from its signed anchor count. This existing proof is exposed unchanged for literal multicycle reuse.

**Definition 1.13 (Literal two-cycle count table).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.table`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.table` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Places the two independently bounded matching counts into the actual dependent cell carrier.

**Theorem 1.14 (The shared default margin is determined).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_default_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_default_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Total mass from first-side margins minus the prescribed named margin gives the remaining actual binary default margin exactly.

**Theorem 1.15 (Actual marginal feasibility equals bounded coin feasibility).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_coin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_coin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected cycle equation forces constant matching counts within each cycle. A nonnegative integral table exists exactly when a bounded integer representation of the named marginal by the two cycle half-lengths exists.

**Theorem 1.16 (Sharp uniform upper conductor on actual cycle margins).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_conductor_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_conductor_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For coprime cycle half-lengths at least two, positive integral vertex margins and any integral strictly interior named target, every scale at least the product of the half-lengths minus one each admits a nonnegative integer table on the actual hidden carrier. The proof consumes the bounded rectangle theorem, not an unbounded coin representation.

**Theorem 1.17 (Actual marginal obstruction at the last Frobenius gap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_conductor_last_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_conductor_last_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the indicated classical Frobenius scale, the unit target with unit cycle vertex margins has no nonnegative integer realization. For half-lengths at least two this exhibits the sharp last positive hole, complementing the upper bound. The arithmetic nonrepresentation is the classical coprimality obstruction.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.Cells`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.LocalCell`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.Vertices`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_coin_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_conductor_last_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_conductor_upper`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.actual_default_margin`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.bounded_coin_middle`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.localTable`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.local_uniform_repr`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerBinary`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerFirst`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.ownerSecond`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.sizes`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.table`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.table_uniform`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalCycleConductor.target`
- Dependency: [D5/S3/Combinatorics/Probability/FixedAlphabetMarkov](FixedAlphabetMarkov.md)
