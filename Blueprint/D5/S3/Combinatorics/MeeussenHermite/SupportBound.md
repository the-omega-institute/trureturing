# Active axes and forced quadratic nodes

## Abstract

Each active axis belongs to a higher node and hence to a triple of axes. The three quadratic subnodes, including loops, span its coordinate vector.

**Definition 1.1 (Active labelled axes).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The union of the supports of the nodes of the skeleton.

**Definition 1.2 (Forced quadratic nodes).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.forcedQuadratics`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/SupportBound.forcedQuadratics` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The degree-two members of the skeleton, with a repeated axis counted as a loop.

**Theorem 1.3 (Loop and triangle inequality).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes_le_forced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes_le_forced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For every skeleton K, its active-axis count is at most its forced degree-two count. If a higher node contains i,j,k, the incidence vectors of ij, ik and jk have sum with signs +,+,- equal to 2e_i. This holds with repeated axes as well as distinct ones. The span contains the independent active coordinate vectors, so there are at least as many quadratic nodes as active axes.

**Theorem 1.4 (Strict support bound).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes_lt_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes_lt_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

A nonempty skeleton also contains a higher-degree node. Its cardinality p is therefore strictly larger than its active-axis count t.

## References

- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes_le_forced`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.activeAxes_lt_card`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/SupportBound.forcedQuadratics`
- Dependency: [D5/S3/Combinatorics/MeeussenHermite/IdealCount](IdealCount.md)
