# Teaching Fully Sensitive Fixed-Block Boolean Compositions

## Abstract

Fully sensitive fixed-block Boolean compositions have sharp teaching and adaptive point-query budgets.

Fix the input block labels and use the full Cartesian product. The candidate functions are the realized functions of FixedBlockBoolean, with one Boolean readout from each block and one outer output table.

**Definition 1.1 (Full block sensitivity).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockTeaching.FullySensitive`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockTeaching.FullySensitive` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each block can change the result in some pair of assignments that agree at all other blocks.

**Definition 1.2 (Unique consistency from point labels).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockTeaching.Teaches`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockTeaching.Teaches` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sally A. Goldman and Michael J. Kearns (1995). *On the Complexity of Teaching*. DOI: [10.1006/JCSS.1995.1003](https://doi.org/10.1006/JCSS.1995.1003). URL: <https://www.sciencedirect.com/science/article/pii/S0022000085710033>.

*Commentary.*

For a target function F and a predicate P selecting the admissible candidates, the sample teaches F when every P-candidate agreeing with F at every sampled point equals F as a whole function. The sample may depend on the target.

**Definition 1.3 (The teaching budget).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockTeaching.teachingBudget`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockTeaching.teachingBudget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index I and finite blocks X i, add 2^|I| to the sum over i of |X i| minus two, using natural subtraction in each summand.

**Theorem 1.4 (A sample for every fully sensitive target).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockTeaching.teaching_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockTeaching.teaching_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite I and finite input blocks, each fully sensitive target has a teaching sample of size at most teachingBudget. The output type is arbitrary and the candidates range over all realized functions.

Each active block has two contextual classes. Choose a representative for each and query their full cube. For each block choose a sensitive edge of the target outer table and query the nonrepresentative values at that edge context. Agreement at the edge endpoints forces any consistent candidate to distinguish the two representatives. Every additional queried value is thereby assigned to the same class in the candidate and target. The cube labels then give equal outputs at any input.

**Theorem 1.5 (Exact worst-case teaching dimension).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockTeaching.teaching_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockTeaching.teaching_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose I and every input block are finite, every block has at least two values, and the output type has three distinct labels. Every fully sensitive target has a teaching set of size at most n within the fully sensitive class exactly when teachingBudget is at most n.

For the lower bound take a function that is nondefault only at one distinguished assignment. A different nondefault value forces that point. Every single-block deviation point can be changed on its own in a fully sensitive competitor, by widening the distinguished class if another block value remains, or by changing that single outer entry in a binary block. Every other deviation mask must also be represented, since changing its outer label preserves the sensitive edges through the distinguished assignment. Choose one sampled point for each mask, using the designated representative deviation on single-block masks. All nonrepresentative single-block deviations are forced in addition. The resulting distinct sample points have the claimed count. With only two output labels, one block with two inputs has two fully sensitive functions and a single label distinguishes them. This shows where the three-label hypothesis is needed for the general teaching lower bound.

**Theorem 1.6 (Exact worst-case adaptive point-query budget).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockTeaching.adaptive_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockTeaching.adaptive_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I and every input block be finite, give each block at least two values, and choose three distinct output labels. A deterministic passive protocol identifies every fully sensitive function with at most n actual point evaluations exactly when the full product has at most n points. The transcript contains both the queried points and their observed labels.

Exhaustive point reads are sufficient. For the lower bound each point can carry either of two nondefault singleton labels with the same default elsewhere. Induct on the protocol and the set of still-possible locations. A query removes at most one location before both options at every surviving location follow the default-answer branch. The budget is taken only over actual class members. The proof also covers stopping and repeated queries. With an empty block index the input space has one point, and both exact budgets are one.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockTeaching.FullySensitive`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockTeaching.Teaches`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockTeaching.adaptive_budget_iff`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockTeaching.teachingBudget`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockTeaching.teaching_budget_iff`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockTeaching.teaching_upper`
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound.md)
- Dependency: [D5/S3/Observer/Separation/FixedBlockBoolean](FixedBlockBoolean.md)
