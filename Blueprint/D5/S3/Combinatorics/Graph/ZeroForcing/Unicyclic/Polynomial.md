# Connected zero forcing on a unicyclic graph

## Abstract

A full-cycle term and a sum over proper arcs give every coefficient of the connected zero forcing polynomial.

**Definition 1.1 (The full cycle and the proper arcs).**

$$\forall (V : Type u), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (h : \operatorname{Connected}\left(G\right)), \forall (c : \operatorname{Walk}\left(G, a, a\right)), \operatorname{unicyclicPolynomial}\left(c, h\right) = \prod_{i : \operatorname{Fin}\left(\operatorname{N}\left(c\right)\right)} \operatorname{computedRoot}\left(c, h, \operatorname{cycleVertex}\left(c, i\right)\right) + \sum_{p : \operatorname{ProperArc}\left(\operatorname{length}\left(c\right) - 3\right)} \sum_{f : Bool \times Bool, \operatorname{OmittedPaths}\left(c, h, \operatorname{vertices}\left(p\right)\right) \land \operatorname{GapTest}\left(c, h, p, f\right)} \prod_{i : \operatorname{Fin}\left(\operatorname{N}\left(c\right)\right)} \operatorname{arcFactor}\left(c, h, p, f, i\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.unicyclicPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

For the supplied closed walk c, let m = length(c) - 3 using natural subtraction, and let N(c) = m + 3. This is the indexing length even when c is not a simple cycle. The vertex at index i in Fin(N(c)) is cycleVertex(c,i) = c.getVert(i.val). All index addition and subtraction are in Fin(N(c)), with natural offsets cast to that type. The proper arcs ProperArc(m) are the pairs p = (s,l) in Fin(N(c)) × Fin(N(c)) satisfying 2 ≤ l.val. The finite set vertices(p) consists of the indices i with (i-s).val < l.val.

For such p, write d = N(c)-l.val and b = s+(l.val-1). The two selected endpoints, in gap order, are b and b+(d+1). The flag pair f consists of Boolean values f.1 and f.2 for these endpoints, respectively. A natural gap position j is blocked if j=0 and f.1 is true, or if j=d+1 and f.2 is true, or if j differs from both of these positions and cycleVertex(c,b+j) has a child in the relation of RootedEnumeration. GapTest(c,h,p,f) requires, for every pair of natural positions i,j with j≤d+1 and i+2≤j, that a block at i implies no block at j.

OmittedPaths(c,h,vertices(p)) requires that for every index outside vertices(p), every descendant of its cycle vertex has at most one child, with the same reflexive transitive descendant relation as in RootedEnumeration. The inner sum is filtered by both OmittedPaths and GapTest. A failed test gives the zero polynomial.

The factor arcFactor(c,h,p,f,i) is in the semiring of natural-coefficient polynomials in X. At an index outside vertices(p) it is 1. At an index inside vertices(p) it is computedRootState(c,h,cycleVertex(c,i),f.1) if i=b, computedRootState(c,h,cycleVertex(c,i),f.2) if i=b+(d+1) and i differs from b, and computedRoot(c,h,cycleVertex(c,i)) at every other selected index. Thus the product over all indices reproduces the selected-root product, with the omitted vertices contributing one. When c is a unique cycle, the first product enumerates full-cycle selections and the filtered sum enumerates proper-arc selections.

**Theorem 1.2 (Every coefficient counts labelled connected forcing sets).**

$$\forall (V : Type u), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (h : \operatorname{Connected}\left(G\right)), \forall (c : \operatorname{Walk}\left(G, a, a\right)), \forall (hc : \operatorname{UniqueCycle}\left(c\right)), \forall (k : \mathbb{N}), \operatorname{coeff}\left(\operatorname{unicyclicPolynomial}\left(c, h\right), k\right) = \operatorname{coefficient}\left(G, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result` (`✓ std3`). ∎

*Resolves.* `Problems/mukherjee-ray-2026-unicyclic-connected-zero-forcing-polynomial` (proved) by `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mukherjee-ray-2026-unicyclic-connected-zero-forcing-polynomial","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

For any finite vertex carrier with decidable equality, take a connected simple graph and a simple cycle walk that traverses its unique undirected cycle exactly once, with any starting vertex on the cycle and either orientation. Uniqueness compares the undirected edge sets of simple cycles. In every natural degree k, the coefficient of the formula counts the actual subsets of size k whose induced subgraph is connected and whose ordinary unique-white-neighbor forces eventually color the entire graph.

A disjoint fort rules out two separated blocked positions. When all blocked positions lie in a single vertex or two consecutive vertices, sweeps from the two selected endpoints color every cycle vertex. The remaining forces follow the attached trees. Restriction to these trees and disjoint union are inverse and preserve total size. Each forcing set has exactly one case, determined by its full cycle or proper arc and the two endpoint flags.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.unicyclicPolynomial`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation](../ConnectedForcingCrossingRefutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ContingentThreshold](../ContingentThreshold.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/CycleConnectedForcing](../CycleConnectedForcing.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest](NativeForest.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration](RootedEnumeration.md)
