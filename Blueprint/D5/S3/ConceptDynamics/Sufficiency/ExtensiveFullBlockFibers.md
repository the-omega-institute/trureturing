# Fine-State Fibers of Extensive Full-Block Evolution

## Abstract

Exact fine-state images and auxiliary alphabet sizes after iterating the canonical extensive full-block rule.

A map b assigns each point of X to a block indexed by I. The participation relation J selects the source blocks for each target block. Use the existing canonical extensive rule T and fullness predicate. For the fiber and alphabet formulas the block map is surjective, so every indexed block is nonempty. The attainable-fiber and per-fiber count formulas use the given coarse step under reflexive participation. The cardinality, diversity, and alphabet formulas use finite point and block types.

The following cases evaluate the definitions directly. With one two-point block, no participation, and all points initially true, the fine rule preserves the all-true state while the coarse step yields false. An indexed empty block is vacuously full, so an initial record marking it false has no fine preimage. A universal participation relation can still send such a record to all true if the record marks another block full. An empty block would contribute a zero factor to the proposed worst-fiber product, even though some initial state always exists.

**Definition 1.1 (Full-block observation).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.fullBits`

*Formalization.* `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.fullBits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a Boolean fine state, the bit at index i is true exactly when every point in block i is true.

**Definition 1.2 (Induced coarse step).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.coarseStep`

*Formalization.* `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.coarseStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The output bit at i is true exactly when there is a participating index j with its input bit true.

**Theorem 1.3 (Exact pointwise evolution).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.iterate_point`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.iterate_point` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any block map, participation relation, fine state, point p and natural t, the point p is true after t canonical steps exactly when it was originally true or its block is full after t steps. Neither finiteness nor surjectivity nor reflexivity is needed for this identity.

The canonical rule retains true points and fills every coarse-positive block. Its definition says that any true output point was already true or its block was coarse-positive. Induct on t, using persistence and fullness at the current step.

**Theorem 1.4 (Complete attainable fine-output fiber).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.attainable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.attainable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume b is surjective and J reflexive. For any initial coarse vector r and any natural t, a fine state y is attained after t steps from some fine state with record r exactly when its full-block vector is the t-fold coarse step applied to r.

The frozen commutation law gives the forward direction. For a proposed output with that full-block vector, choose its initial state blockwise. Put all true in initially full blocks, all false in newly full blocks, and copy the proposed output in the blocks still nonfull at time t. Nonempty blocks give the required initially nonfull bits. Coarse persistence and the pointwise identity prove that the resulting time-t output is exactly y.

**Theorem 1.5 (Cardinality in every coarse fiber).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.attained_card`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.attained_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite point and block types, a surjective block map and reflexive participation, the number of attainable time-t fine states for initial record r is the product indexed by I, with factor one for a block that is full at time t and factor one less than 2 raised to its size for a block that is still nonfull.

The attainable-fiber characterization reduces the count to all Boolean fields with one given full-block record. Decompose the fields into the dependent product of independent functions on the actual block fibers. A prescribed full block has exactly its all-true assignment; a prescribed nonfull block allows all Boolean assignments except that assignment.

**Theorem 1.6 (Worst-fiber diversity).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.worst_diversity`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.worst_diversity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maximum number of distinct time-t fine outputs over initial coarse records equals the product over all blocks of one less than 2 raised to the block size, for every natural t and any participation relation.

Every nonempty block has at least one nonfull assignment, giving the upper estimate on each factor. The all-false coarse vector is fixed by the coarse step and achieves equality for every time t. Adjoining self-participation to an arbitrary relation leaves the fine rule unchanged, so the same maximum applies.

**Theorem 1.7 (Exact alphabet for post hoc point queries).**

Lean statement: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.point_decoder_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.point_decoder_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the initial full-block vector and a natural t, one auxiliary label drawn from Fin m permits a common deterministic decoder to answer every point query at time t, for every initial fine state, exactly when m is at least the worst-fiber product.

The frozen minimal-label criterion supplies the exact alphabet size for determining a complete output in a record fiber. A common point decoder determines the complete output by function extensionality. Conversely the target recovery criterion constructs a full-state decoder from the joint coarse record and label, which can be evaluated at any requested point. The single label is chosen before the query point. Singleton blocks contribute one and impose no additional alphabet cost. The empty block family has product one, accounting for the unique empty fine state. The participation relation may be arbitrary.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.attainable_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.attained_card`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.coarseStep`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.fullBits`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.iterate_point`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.point_decoder_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers.worst_diversity`
- Dependency: [D5/S3/ConceptDynamics/Appeal/MinimalAppealLabelCount](../Appeal/MinimalAppealLabelCount.md)
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../Restoration/TargetRecoveryCriterion.md)
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness](ExtensiveObservationUniqueness.md)
