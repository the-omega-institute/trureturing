# The two rooted states

## Abstract

Two child recurrences enumerate rooted selections by their number of initially colored vertices.

**Definition 1.1 (One state for each omission flag).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRootState`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRootState` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

A selection of the rooted tree contains the root and is closed under taking parents. At every selected vertex at most one child can be omitted. An omitted child's rooted subtree must be a path, with at most one child at each vertex. The false flag requires every child of the root to be selected. The true flag requires exactly one omitted path child. Both states multiply by X for the root. The false state multiplies the total child polynomials. The true state sums, over eligible omitted children, the product of the total polynomials of all other children.

**Definition 1.2 (Total at a vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRoot`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRoot` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

The total polynomial adds the two states. Starting from zero, each round uses the previous round's values at the children. A number of rounds greater than the forest's maximum depth minus the depth of the vertex yields the rooted enumerator. At a leaf the empty product gives X in the false state and the empty sum gives zero in the true state. Restriction to child subtrees and disjoint union with the root preserve the labels and total size.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRoot`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRootState`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest](NativeForest.md)
