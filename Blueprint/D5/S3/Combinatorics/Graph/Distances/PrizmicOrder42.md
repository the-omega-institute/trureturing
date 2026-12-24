# Prizmic Question 7.1 at cubic order 42

## Abstract

Every cubic order-42 Wiener minimizer has diameter at most 6. The finite row of Question 7.1 follows using the published diameter-four exclusion.

**Definition 1.1 (Wiener minimizer).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.IsWienerMinimizer`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.IsWienerMinimizer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A graph is a global Wiener minimizer when it belongs to InClass and its Wiener index is no larger than that of every graph in InClass.

**Theorem 1.2 (Minimizers have diameter at most six).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.diam_le_six_of_isWienerMinimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.diam_le_six_of_isWienerMinimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every global Wiener minimizer in InClass has diameter at most 6, because diameter at least 7 forces Wiener index at least 2787 while the witness has value 2783.

**Theorem 1.3 (Existence of a bounded-diameter minimizer).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.exists_wiener_minimizer_diam_le_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.exists_wiener_minimizer_diam_le_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The registered order-42 event holds. A global Wiener minimizer exists and one such minimizer has diameter at most 6.

**Definition 1.4 (Minimum feasible diameter).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.minimumDiameter`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.minimumDiameter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

minimumDiameter is the least diameter attained by a graph in InClass.

**Theorem 1.5 (Diameter-four exclusion gives minimum diameter five).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.minimumDiameter_eq_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.minimumDiameter_eq_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every graph in InClass has diameter different from 4, then the least feasible diameter is 5. The Lean theorem explicitly assumes this exclusion. Buset’s published upper bound of 38 vertices at maximum degree 3 and diameter at most 4 supplies the premise.

**Theorem 1.6 (Cubic order-42 row under the diameter-four exclusion).**

$$\left(\forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(42\right)\right),\; \operatorname{InClass}\left(G\right) \Rightarrow \operatorname{diam}\left(G\right) \ne 4\right) \Rightarrow \left(\exists H \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(42\right)\right),\; \operatorname{IsWienerMinimizer}\left(H\right) \land \operatorname{diam}\left(H\right) \le minimumDiameter + 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.question_7_1_order42` (`✓ std3`). ∎

*Resolves.* `Problems/prizmic-2026-question-7-1-cubic-order-42` (proved) by `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.question_7_1_order42`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"prizmic-2026-question-7-1-cubic-order-42","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.question_7_1_order42","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mark Vladimir Prizmic (2026). *A cubic counterexample to the minimum-diameter conjecture for the Wiener index of regular graphs*. DOI: [10.48550/arXiv.2612.04745](https://doi.org/10.48550/arXiv.2612.04745). URL: <https://arxiv.org/abs/2612.04745v1>.

*Commentary.*

Under the external diameter-four exclusion, there is a global Wiener minimizer with diameter at most minimumDiameter + 1. Buset’s degree–diameter bound supplies the exclusion and gives minimumDiameter = 5 together with the diameter-five witness and the radius-three bound. This result addresses the cubic order-42 instance of Question 7.1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.IsWienerMinimizer`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.diam_le_six_of_isWienerMinimizer`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.exists_wiener_minimizer_diam_le_six`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.minimumDiameter`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.minimumDiameter_eq_five`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.question_7_1_order42`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness](PrizmicOrder42Witness.md)
