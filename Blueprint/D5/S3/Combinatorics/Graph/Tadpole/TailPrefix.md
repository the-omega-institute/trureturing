# The Longest Passing Tail Prefix

## Abstract

A finite sum of products computes the length of the passing tail prefix.

**Definition 1.1 (height).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.height`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For natural numbers a,s,k, height(a,s,k) = a + k · s.

**Definition 1.2 (heightBound).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.heightBound`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.heightBound` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For natural numbers n,a,s, heightBound(n,a,s) = 1 + Nat.div(n − a,s), using natural subtraction and division.

**Theorem 1.3 (index_lt_heightBound_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.index_lt_heightBound_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.index_lt_heightBound_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If 1 ≤ a ≤ n and 0 < s, then k < heightBound(n,a,s) exactly when 1 ≤ height(a,s,k) ≤ n.

**Definition 1.4 (selectedTail).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.selectedTail`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.selectedTail` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

selectedTail(n,a,s,L) filters the labels i in Fin n to those whose i.val + 1 belongs to the image of Finset.range(L) under height(a,s).

**Theorem 1.5 (mem_selectedTail_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.mem_selectedTail_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.mem_selectedTail_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

A label i in Fin n belongs to selectedTail(n,a,s,L) if and only if some k < L satisfies i.val + 1 = height(a,s,k).

**Theorem 1.6 (selectedTail_zero).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.selectedTail_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.selectedTail_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

selectedTail(n,a,s,0) is empty for all natural n,a,s.

**Definition 1.7 (CycleTest).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.CycleTest`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.CycleTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For C a finset in Fin m, CycleTest(C,D,R,i) requires D(x,u) ≠ R(x) + i for every u in C and x in Fin m outside C. Here D is a two-label and R a one-label natural-valued function.

**Definition 1.8 (TailTest).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.TailTest`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.TailTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

TailTest(a,s,R,i) requires that if R < i and i % 2 = R % 2, then R + 2a ≤ i and 2s divides i − R − 2a, with natural-number arithmetic.

**Definition 1.9 (MixedTests).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.MixedTests`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.MixedTests` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

MixedTests(C,D,R,a,s,i) requires both CycleTest(C,D,R,i) and TailTest(a,s,R(u),i) for every u in C.

**Theorem 1.10 (mixedTests_on_prefix_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.mixedTests_on_prefix_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.mixedTests_on_prefix_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If 1 ≤ a ≤ n, 0 < s and L ≤ heightBound(n,a,s), every k < L passes MixedTests at height(a,s,k) exactly when both mixed observer conditions hold. For each u in C and i in selectedTail(n,a,s,L), any x in Fin m with D(x,u) = R(x) + (i.val + 1) must belong to C, and any j in Fin n with i.val + 1 = R(u) + 2 · (j.val + 1) must belong to selectedTail(n,a,s,L).

**Definition 1.11 (firstFailure).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.firstFailure`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.firstFailure` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a decidable predicate pass on the naturals, firstFailure(N,pass) is Finset.min′ of the failing indices in Finset.range(N) together with the sentinel N.

**Definition 1.12 (longestPrefix).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

longestPrefix(C,D,R,n,a,s) is firstFailure with bound heightBound(n,a,s) and predicate k ↦ MixedTests(C,D,R,a,s,height(a,s,k)).

**Theorem 1.13 (longestPrefix_spec).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The length returned by longestPrefix is at most heightBound(n,a,s). All earlier indices pass the mixed tests, and the index at that length fails if it is below heightBound(n,a,s).

**Theorem 1.14 (le_longestPrefix_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.le_longestPrefix_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.le_longestPrefix_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

L ≤ longestPrefix(C,D,R,n,a,s) exactly when L ≤ heightBound(n,a,s) and every index k < L passes MixedTests(C,D,R,a,s,height(a,s,k)).

**Theorem 1.15 (Counting the consecutive passing indices).**

$$\forall (m: \mathbb{N}), \forall (C: \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)), \forall (D: \operatorname{Fin}\left(m\right) \to \left(\operatorname{Fin}\left(m\right) \to \mathbb{N}\right)), \forall (R: \operatorname{Fin}\left(m\right) \to \mathbb{N}), \forall (n, a, s: \mathbb{N}), \operatorname{longestPrefix}\left(C, D, R, n, a, s\right) = \sum_{j \in \operatorname{Finset.range}\left(\operatorname{heightBound}\left(n, a, s\right)\right)} \prod_{k \in \operatorname{Finset.range}\left(j + 1\right)} \operatorname{ite}\left(\operatorname{MixedTests}\left(C, D, R, a, s, \operatorname{height}\left(a, s, k\right)\right), 1, 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix_eq_sum_prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Fix a set C of cycle labels in Fin m, a function D from pairs of labels to natural numbers, and a natural-valued function R on cycle labels. For natural n, a and s, set N = 1 + (n − a) / s using natural-number subtraction and division. At height h = a + ks let P(k) indicate that both mixed tests pass. The cycle test requires D(x,u) ≠ R(x) + h for every u in C and x outside C. The tail test requires h ≥ R(u) + 2a and 2s to divide h − R(u) − 2a for every u in C for which h exceeds R(u) and has the same parity as R(u).

The prefix length is the sum over 0 ≤ j < N of the product of P(k) over 0 ≤ k ≤ j. If the first failure is at index L, the product is one exactly for j < L, since every later product includes the failing factor. If every test passes, all N products contribute one. When 1 ≤ a ≤ n and s > 0, the bound N counts the progression terms of heights from 1 through n.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.CycleTest`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.MixedTests`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.TailTest`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.firstFailure`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.height`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.heightBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.index_lt_heightBound_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.le_longestPrefix_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix_eq_sum_prod`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.longestPrefix_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.mem_selectedTail_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.mixedTests_on_prefix_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.selectedTail`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/TailPrefix.selectedTail_zero`
