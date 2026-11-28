# The Lower Detour Different-Distance Number of Lollipops

## Abstract

The least order of an inclusion-maximal detour different-distance set in a lollipop.

Problem 4.3 asks for the lower detour different-distance number of lollipops, among other graph families. In the notation of Theorem 2.8, this theorem takes a clique of order d+1 with a pendant path of n edges.

**Definition 1.1 (Vertex labels).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \operatorname{Vertex}\left(d, n\right)=\operatorname{Fin}\left(d+n+1\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The attachment has label d. The other clique vertices have smaller labels.

**Definition 1.2 (Lollipop adjacency).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, n\right)), \forall (y:\operatorname{Vertex}\left(d, n\right)), \operatorname{Adj}\left(\operatorname{lollipop}\left(d, n\right), x, y\right) \iff x \neq y \land ((\operatorname{val}\left(x\right) \leq d \land \operatorname{val}\left(y\right) \leq d) \lor (d \leq \operatorname{val}\left(x\right) \land d \leq \operatorname{val}\left(y\right) \land (\operatorname{val}\left(x\right)+1=\operatorname{val}\left(y\right) \lor \operatorname{val}\left(y\right)+1=\operatorname{val}\left(x\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lollipop` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Distinct clique vertices are adjacent. Along the attached path, adjacency joins successive labels.

**Definition 1.3 (Simple-path lengths).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, n\right)), \forall (y:\operatorname{Vertex}\left(d, n\right)), \operatorname{pathLengths}\left(x, y\right)=\operatorname{Set.ofPred}(\lambda (L:\mathbb{N}), \exists (p:\operatorname{Walk}\left(\operatorname{lollipop}\left(d, n\right), x, y\right)), \operatorname{IsPath}\left(p\right) \land \operatorname{length}\left(p\right)=L)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.pathLengths` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Walk lengths count edges. IsPath requires that the support list has no repeated vertices.

**Definition 1.4 (Detour distance).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, n\right)), \forall (y:\operatorname{Vertex}\left(d, n\right)), \operatorname{detourDistance}\left(x, y\right)=\operatorname{sSup}\left(\operatorname{pathLengths}\left(x, y\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.detourDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

A simple walk between old vertices avoids a newly attached terminal leaf. A simple walk starting at that leaf uses its unique incident edge and continues as a simple walk in the old graph. In the base clique, a simple walk between distinct endpoints can visit every vertex. The nil walk gives length zero on the diagonal.

**Definition 1.5 (Longest simple-walk length).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, n\right)), \forall (y:\operatorname{Vertex}\left(d, n\right)), \operatorname{detourFormula}\left(x, y\right)=\operatorname{ite}\left(x=y, 0, \operatorname{ite}\left(\operatorname{val}\left(x\right) < d \lor \operatorname{val}\left(y\right) < d, \operatorname{max}\left(d, \operatorname{max}\left(\operatorname{val}\left(x\right), \operatorname{val}\left(y\right)\right)\right), (\operatorname{val}\left(x\right)-\operatorname{val}\left(y\right))+(\operatorname{val}\left(y\right)-\operatorname{val}\left(x\right))\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.detourFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The terminal-leaf recurrence proves that this value belongs to the set of native simple-walk lengths and bounds every member of that set.

**Definition 1.6 (Detour different-distance sets).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\operatorname{Vertex}\left(d, n\right)\right)), \operatorname{IsDDD}\left(S\right) \iff S \neq \emptyset \land S \neq \operatorname{univ}\left(\operatorname{Vertex}\left(d, n\right)\right) \land (\forall (w:\operatorname{Vertex}\left(d, n\right)), \forall (x:\operatorname{Vertex}\left(d, n\right)), \forall (y:\operatorname{Vertex}\left(d, n\right)), (\neg (w \in S) \land x \in S \land y \in S \land x \neq y) \implies \operatorname{detourDistance}\left(w, x\right) \neq \operatorname{detourDistance}\left(w, y\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.IsDDD` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Definition 1.1 requires every outside vertex to distinguish every two selected vertices.

**Definition 1.7 (Maximal-set orders).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \operatorname{maximalOrders}\left(d, n\right)=\operatorname{Set.ofPred}(\lambda (r:\mathbb{N}), \exists (S:\operatorname{Finset}\left(\operatorname{Vertex}\left(d, n\right)\right)), \operatorname{IsDDD}\left(S\right) \land (\forall (T:\operatorname{Finset}\left(\operatorname{Vertex}\left(d, n\right)\right)), (\operatorname{IsDDD}\left(T\right) \land S \subseteq T) \implies T \subseteq S) \land \operatorname{card}\left(S\right)=r)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.maximalOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The universal clause ranges over all detour different-distance supersets.

**Definition 1.8 (Values by clique and path size).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), \operatorname{lowerFormula}\left(d, n\right)=\operatorname{ite}\left(d=2, 2, \operatorname{ite}\left(n < d, n+1, \operatorname{ite}\left(n=d, d, 3\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lowerFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The four branches compare the number d of nonattachment clique vertices with the tail length n.

**Theorem 1.9 (Least maximal order).**

$$\forall (d:\mathbb{N}), \forall (n:\mathbb{N}), (2 \leq d \land 1 \leq n) \implies \operatorname{IsLeast}\left(\operatorname{maximalOrders}\left(d, n\right), \operatorname{ite}\left(d=2, 2, \operatorname{ite}\left(n < d, n+1, \operatorname{ite}\left(n=d, d, 3\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lower_detour_different_distance` (`✓ std3`). ∎

*Resolves.* `Problems/alsinai-ahmed-lollipop-lower-detour-number` (proved) by `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lower_detour_different_distance`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alsinai-ahmed-lollipop-lower-detour-number","declaration_gid":"D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lower_detour_different_distance","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The pendant path is the unique maximal set with no nonattachment clique vertex. Every other maximal set selects one such vertex and a set of positive tail indices. Collisions force integer midpoints and force k to be selected when an index d+2k is selected. Consecutive selected indices therefore have a common odd gap, and index d is excluded. For n at most d the largest feasible interval gives the least order when d is at least three. For 3 ≤ d < n, the proof chooses an odd prime p and a pair a, b = a+p with 1 ≤ a < d < b ≤ n, a of the same parity as d, a ≤ p, and b+p > n. Since a is below d and b has parity opposite to d, the pair avoids the mixed-index closure trigger. Any feasible progression containing the pair has positive gap dividing p. Gap 1 would include the forbidden index d. With gap p, a and b exhaust the progression because a−p ≤ 0 and b+p > n. For d = 2 and n ≥ 1, the proof chooses an odd prime p with n+2 < 2p and p ≤ n+2. The upper bound places the positive index p−2 on the tail, with p = 3 giving index 1 when n = 1. Any feasible progression of at least two terms has first index s and gap c = s+2. Containing p−2 then forces c to divide p. Since c > 1, the gap must be p and the second index 2p−2 exceeds n. Thus the singleton supplies a maximal set of order two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.IsDDD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.detourDistance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.detourFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lollipop`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lowerFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.lower_detour_different_distance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.maximalOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.pathLengths`
