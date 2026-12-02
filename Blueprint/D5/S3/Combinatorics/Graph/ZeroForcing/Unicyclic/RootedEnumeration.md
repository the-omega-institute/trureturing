# The two rooted states

## Abstract

Two child recurrences enumerate rooted selections by their number of initially colored vertices.

**Definition 1.1 (One state for each omission flag).**

$$\forall (V : Type u), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (c : \operatorname{Walk}\left(G, a, a\right)), \forall (h : \operatorname{Connected}\left(G\right)), \forall (w : V), \forall (b : Bool), \operatorname{computedRootState}\left(c, h, w, b\right) = \left\{\begin{aligned}X \prod_{j \in \operatorname{Children}\left(c, h, w\right)} \operatorname{computedRoot}\left(c, h, j\right) & b = false\\X \sum_{i \in \operatorname{PathChildren}\left(c, h, w\right)} \prod_{j \in \operatorname{Children}\left(c, h, w\right) \setminus \{i\}} \operatorname{computedRoot}\left(c, h, j\right) & b = true\end{aligned}\right.$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRootState` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

All values lie in the semiring of natural-coefficient polynomials in X. Fix c and the connectedness proof h. The residual graph is G with c.edgeSet deleted. For each vertex v, root(c,h,v) chooses a vertex of c.support reachable from v in the residual graph, using the existence proof in NativeForest. The depth(c,h,v) is the residual graph distance from that chosen root to v. Children(c,h,w) is the finite set of vertices v adjacent to w in the residual graph whose depth is depth(c,h,w)+1. Descendants are given by reflexive transitive closure of the child relation. PathChildren(c,h,w) is the subset of Children(c,h,w) consisting of u such that for every descendant v of u, any two children of v are equal, including the case where v is a leaf.

For a unique cycle the two states enumerate selections containing the root and closed under taking parents. At every selected vertex at most one child can be omitted. An omitted child's rooted subtree must be a path. The false flag requires every child of the root to be selected. The true flag requires exactly one omitted path child.

**Definition 1.2 (Total at a vertex).**

$$\forall (V : Type u), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (c : \operatorname{Walk}\left(G, a, a\right)), \forall (h : \operatorname{Connected}\left(G\right)), \forall (w : V), \operatorname{computedRoot}\left(c, h, w\right) = \operatorname{rootRounds}\left(c, h, (\operatorname{sup}_{v \in V} \operatorname{depth}\left(c, h, v\right) - \operatorname{depth}\left(c, h, w\right)) + 1, w\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRoot` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

For a natural round n, rootRounds(c,h,n,w) is a natural-coefficient polynomial. Round zero has value zero at every w. Round n+1 at w is the sum of the false and true branches in the state formula above, replacing each occurrence of computedRoot(c,h,v) by rootRounds(c,h,n,v). The supremum in the round bound is the Finset.univ supremum of depth over all vertices, and the subtraction is natural subtraction. The round bound is exactly that supremum minus the depth of w plus one.

At a leaf the empty product gives X in the false state and the empty sum gives zero in the true state. For a unique cycle, restriction to child subtrees and disjoint union with the root preserve the labels and total size, and the specified round yields the rooted enumerator.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRoot`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.computedRootState`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest](NativeForest.md)
