# Finite labelled Ferrers ideals

## Abstract

A multiset of labelled axes is its coordinatewise multiplicity vector. Removing the base and splitting by the forced skeleton gives an exact finite count.

**Definition 1.1 (Extra ideal).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsExtraIdeal`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsExtraIdeal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

A finite set of multiset nodes of degree at least two contains every submultiset of degree at least two of each of its nodes. Degree is multiset cardinality.

**Definition 1.2 (Forced skeleton).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeleton`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeleton` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The subset of extra nodes lying below some node of degree at least three.

**Definition 1.3 (Closed forced part).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsSkeleton`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsSkeleton` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

An extra ideal equal to its own skeleton.

**Theorem 1.4 (Skeleton membership).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_skeleton`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_skeleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

A node belongs to the skeleton exactly when it belongs to the ideal and lies below a member of degree at least three.

**Definition 1.5 (Quadratic nodes).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.quadratics`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.quadratics` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

All multisets of degree two on the labelled axes, including repeated axes.

**Theorem 1.6 (Degree-two membership).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_quadratics`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_quadratics` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Membership of the full quadratic set is equivalent to degree two.

**Theorem 1.7 (Number of quadratic nodes).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.card_quadratics`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.card_quadratics` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The full quadratic set on r axes has cardinality choose(r+1,2), by the second symmetric power count.

**Definition 1.8 (Forced and free decomposition).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletonFiberEquiv`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletonFiberEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For fixed skeleton K of size at most m, remove K from the ideal to obtain an arbitrary subset of the remaining quadratic nodes with m minus |K| members. The inverse adjoins that subset to K.

**Theorem 1.9 (Exact fiber count).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletonFiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletonFiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The fiber has cardinality choose(|quadratics minus K|, m minus |K|). The bijection retains every coordinate labelling and includes the zero-binomial cases.

**Definition 1.10 (Origin and unit vectors).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.base`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.base` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The base has the empty multiset and each singleton multiset of a labelled axis.

**Definition 1.11 (Removal of the base).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.fullIdealEquiv`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.fullIdealEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Lower ideals containing the base correspond to extra ideals by removal and restoration of the base.

**Definition 1.12 (Coordinatewise order isomorphism).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.nodeOrderIso`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.nodeOrderIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The multiplicity function sends multiset inclusion to coordinatewise order on natural-valued vectors, with finite-support inverse on a finite axis set.

**Theorem 1.13 (Degree of a vector).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.nodeOrderIso_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.nodeOrderIso_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The sum of the coordinates of the multiplicity vector equals the cardinality of its multiset.

**Definition 1.14 (Literal Ferrers ideal).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsLabelledIdeal`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsLabelledIdeal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

A finite coordinatewise lower set in N^r containing all degree-zero and degree-one vectors and having exactly m members of degree at least two.

**Definition 1.15 (Coordinate and multiset ideals).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.coordinateIdealEquiv`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.coordinateIdealEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Transport along the multiplicity order isomorphism and remove the base to obtain the equivalent extra ideal.

**Definition 1.16 (A-triangle count).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.idealCount`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.idealCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

A_m(r) is the cardinality of the type of finite labelled coordinatewise lower ideals containing the base and having m extras. This is the source A-triangle entry a_(m+r+1,r).

**Theorem 1.17 (Bound on degree).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.degree_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.degree_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

A node of degree d in an extra ideal forces the distinct prefixes of lengths 2 through d, so d is at most the number of extras plus one.

**Definition 1.18 (Finite set of bounded nodes).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.boundedNodes`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.boundedNodes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

All multisets of degree at most m+1 form a finite set via the finite symmetric powers on the labelled axes.

**Theorem 1.19 (Finiteness of the actual count).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.finite_idealCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.finite_idealCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Every coordinatewise ideal of the specified size lies in the finite family obtained from subsets of the degree bound.

**Definition 1.20 (Finite skeleton family).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletons`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletons` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

All skeletons of size at most m, enumerated within the finite degree bound.

**Theorem 1.21 (Exact enumeration domain).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_skeletons`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_skeletons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Membership of the skeleton family is equivalent to being a skeleton of size at most m.

**Theorem 1.22 (Count over skeleton fibers).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.idealCount_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/IdealCount.idealCount_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Sum the binomial counts of the free quadratic subsets over every possible labelled skeleton. The fibers form a disjoint partition of the actual finite ideals.

## References

- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsExtraIdeal`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsLabelledIdeal`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.IsSkeleton`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.base`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.boundedNodes`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.card_quadratics`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.coordinateIdealEquiv`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.degree_bound`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.finite_idealCount`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.fullIdealEquiv`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.idealCount`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.idealCount_sum`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_quadratics`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_skeleton`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.mem_skeletons`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.nodeOrderIso`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.nodeOrderIso_degree`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.quadratics`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeleton`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletonFiberEquiv`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletonFiber_card`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/IdealCount.skeletons`
