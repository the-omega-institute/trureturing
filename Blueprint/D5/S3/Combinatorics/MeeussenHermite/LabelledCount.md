# Counting on the active axes

## Abstract

Relabelling each skeleton onto its exact active support yields the A-triangle count on all labelled axes.

**Definition 1.1 (Transport of labelled nodes).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.relabel`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.relabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

An injective axis labelling maps each multiset and hence each finite set of nodes injectively.

**Definition 1.2 (Full-support skeletons).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.compressedSkeletons`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.compressedSkeletons` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Skeletons with at most m nodes on t labelled axes and every one of those axes active.

**Theorem 1.3 (Exact labelled ideal enumeration).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.labelledCount_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.labelledCount_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For every r,m, A_m(r) is the sum over 0 ≤ t ≤ m of choose(r,t) times the sum over full-support skeletons K on t axes of choose(choose(r+1,2)-b,m-p), where p=|K| and b is the forced quadratic count. The support fiber is transported by the increasing bijection onto the chosen t-element axis set. If t exceeds r the binomial factor is zero.

## References

- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.compressedSkeletons`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.labelledCount_formula`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/LabelledCount.relabel`
- Dependency: [D5/S3/Combinatorics/MeeussenHermite/SupportBound](SupportBound.md)
