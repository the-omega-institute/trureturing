# Minor closure of finite SPN graphs

## Abstract

Establish SPN graph minor closure through finite connected branch sets and elementary graph operations.

**Definition 1.1 (Connected branch sets).**

Lean statement: `D5/S3/LinearAlgebra/SpnMinorClosure.IsGraphMinor`

*Formalization.* `D5/S3/LinearAlgebra/SpnMinorClosure.IsGraphMinor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A minor model labels each original vertex by either a target vertex or no label. Every target vertex has a nonempty branch set. Every pair in a branch set is joined by a finite original walk contained in that set. Each target adjacency has an original edge between its two branch sets. The partial labeling makes the branch sets disjoint.

**Theorem 1.2 (Equivalence with finite graph operations).**

Lean statement: `D5/S3/LinearAlgebra/SpnMinorClosure.isGraphMinor_iff_operations`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnMinorClosure.isGraphMinor_iff_operations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a model with a nonsingleton branch set, choose an internal edge and contract it by the native simple graph map. The labels descend to the quotient because the two endpoints have the same label. In the image of a branch walk, omit steps whose endpoint images coincide. Each target edge still has an incident-edge witness. The vertex cardinality decreases. Once every branch set is a singleton, delete the unused vertices and excess edges and relabel.

In reverse, vertex and edge deletion and relabeling have singleton branch models. A single-edge contraction has one two-vertex connected branch set and all other branch sets are singletons. Composition lifts each intermediate branch walk using its original connected branch sets and edge witnesses. Induction over the operations therefore gives a branch-set model.

**Theorem 1.3 (Every finite graph minor of an SPN graph is SPN).**

Lean statement: `D5/S3/LinearAlgebra/SpnMinorClosure.minor_closed`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnMinorClosure.minor_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Leslie Hogben; Naomi Shaked-Monderer (2019). *SPN Graphs*. DOI: [10.13001/1081-3810.3747](https://doi.org/10.13001/1081-3810.3747). URL: <https://journals.uwyo.edu/index.php/ela/article/download/1989/1989>.

*Acknowledgement.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

For vertex deletion, extend a real copositive matrix by zero rows and columns using a rectangular nonnegative congruence. Restrict the resulting SPN decomposition to the retained vertices. Edge deletion and vertex relabeling use the support and equivalence lemmas. The edge-contraction theorem supplies the remaining elementary operation. The finite operation characterization and induction give the result for every ordinary graph minor.

This proves the finite-graph assertion of Conjecture 5.4 on p. 385. Lemma 4.2 of the 2016 paper gives the subgraph property. Graph edges can have zero matrix entries, and both summands of an SPN decomposition have unrestricted graph support. The support-equivalence theorem transfers the result to exact matrix realization.

## References

- Truth anchor: `D5/S3/LinearAlgebra/SpnMinorClosure.IsGraphMinor`
- Truth anchor: `D5/S3/LinearAlgebra/SpnMinorClosure.isGraphMinor_iff_operations`
- Truth anchor: `D5/S3/LinearAlgebra/SpnMinorClosure.minor_closed`
- Dependency: [D5/S3/LinearAlgebra/SpnReductions](SpnReductions.md)
