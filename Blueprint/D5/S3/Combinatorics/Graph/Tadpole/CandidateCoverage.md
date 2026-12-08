# Tail Prefixes, Coverage, and Strict Extensions of Tadpole Candidates

## Abstract

Arithmetic tail prefixes form a finite family of detour different-distance sets that covers every such set under inclusion, with an arithmetic count of strict candidate extensions.

The tadpole T(m,n) attaches an n-edge path to one vertex of the m-cycle. A detour different-distance set, or DDD set, is a nonempty proper vertex set for which each outside vertex has pairwise distinct detour distances to the selected vertices. A candidate index consists of an admissible cycle part and either the empty-tail parameters (0,1) or a start and odd step between 1 and n. The latter parameters give the longest bounded tail prefix that passes the mixed tests.

**Definition 1.1 (cycleResiduePart).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.cycleResiduePart`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.cycleResiduePart` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

cycleResiduePart(m,a,q) filters all x in Fin m by x.val % q = a.

**Definition 1.2 (admissibleCycleParts).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.admissibleCycleParts`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.admissibleCycleParts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

admissibleCycleParts(m) is the union of all singleton labels, the pairs of opposite val parity when m is even, and cycleResiduePart(m,a,q) for values a,q of labels in Fin m where 1 ≤ a < q, q > 1 is an odd divisor of m, and Nat.div(m,q) ≥ 3.

**Definition 1.3 (candidateTailParameters).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateTailParameters`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateTailParameters` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

candidateTailParameters(n) contains (0,1) and all pairs (a,s) with 1 ≤ a,s ≤ n and s % 2 = 1.

**Definition 1.4 (CandidateIndex).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CandidateIndex`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CandidateIndex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

CandidateIndex(m) has fields cycle of type Finset (Fin m), and start and step of type ℕ. Equality is decidable.

**Definition 1.5 (candidateIndices).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

candidateIndices(m,n) takes the product of admissibleCycleParts(m) and candidateTailParameters(n), then maps (C,(a,s)) to the CandidateIndex with cycle C, start a and step s.

**Definition 1.6 (candidateLength).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateLength`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

candidateLength(n,i) is zero if i.start = 0. Otherwise, writing a = i.start and s = i.step, it sums over 0 ≤ j < heightBound(n,a,s) the product over 0 ≤ k ≤ j of the MixedTests indicators at height(a,s,k), using i.cycle, cycleDistance, and cycleDepth. TailPrefix.longestPrefix_eq_sum_prod identifies this sum with the first failure index or the bound if every test passes.

**Definition 1.7 (candidate).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

candidate(n,i) = prefixCandidate(n,i.cycle,i.start,i.step,candidateLength(n,i)).

**Theorem 1.8 (candidate_prefix_valid).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_prefix_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_prefix_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For i in candidateIndices(m,n), i.step is positive and every k < candidateLength(n,i) satisfies 1 ≤ height(i.start,i.step,k) ≤ n.

**Theorem 1.9 (candidate_card).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For i in candidateIndices(m,n), card(candidate(n,i)) = card(i.cycle) + candidateLength(n,i).

**Theorem 1.10 (candidateIndices_nonempty).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For m ≥ 3 and n ≥ 1, candidateIndices(m,n) is nonempty.

**Theorem 1.11 (exists_maximal_candidate_card_tail_add_one).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_maximal_candidate_card_tail_add_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_maximal_candidate_card_tail_add_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For m ≥ 3 and n ≥ 1, some i in candidateIndices(m,n) satisfies Maximal IsDDD (candidate(n,i)) and card(candidate(n,i)) = n + 1.

**Theorem 1.12 (Every indexed candidate is a DDD set).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_isDDD`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_isDDD` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For m ≥ 3 and any natural tail length n, every i in candidateIndices(m,n) satisfies IsDDD(candidate(n,i)). The admissible cycle part is nonempty and proper. It contains the cycle observers that tie two selected cycle vertices, and its selected vertices have distinct detour distances from the attachment. The odd-step tail prefix contains the tail observers that tie two selected tail vertices. The mixed tests ensure that any observer tying a selected cycle vertex and a selected tail vertex is also selected.

**Theorem 1.13 (Every DDD set is contained in an indexed candidate).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_candidate_superset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_candidate_superset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For m ≥ 3 and n ≥ 1, every finset S in Vertex(m,n) with IsDDD(S) is contained in candidate(n,i) for some i in candidateIndices(m,n). If S lies entirely on the tail, use the full attached path including the cycle attachment vertex. Otherwise the cycle part of S is admissible and is kept. Use the empty-tail index if S has no tail vertices. A nonempty selected tail is a bounded odd-step prefix, with step 1 available for a singleton. Its mixed observer conditions show that each term passes the tests, so the longest passing prefix with the same start and step contains it.

**Definition 1.14 (height).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.height`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For natural numbers a,s,k, height(a,s,k) = a + k · s.

**Definition 1.15 (heightBound).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.heightBound`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.heightBound` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For natural numbers n,a,s, heightBound(n,a,s) = 1 + Nat.div(n − a,s), using natural subtraction and division.

**Theorem 1.16 (index_lt_heightBound_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.index_lt_heightBound_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.index_lt_heightBound_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If 1 ≤ a ≤ n and 0 < s, then k < heightBound(n,a,s) exactly when 1 ≤ height(a,s,k) ≤ n.

**Definition 1.17 (selectedTail).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.selectedTail`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.selectedTail` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

selectedTail(n,a,s,L) filters the labels i in Fin n to those whose i.val + 1 belongs to the image of Finset.range(L) under height(a,s).

**Theorem 1.18 (mem_selectedTail_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mem_selectedTail_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mem_selectedTail_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

A label i in Fin n belongs to selectedTail(n,a,s,L) if and only if some k < L satisfies i.val + 1 = height(a,s,k).

**Theorem 1.19 (selectedTail_zero).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.selectedTail_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.selectedTail_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

selectedTail(n,a,s,0) is empty for all natural n,a,s.

**Definition 1.20 (CycleTest).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CycleTest`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CycleTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For C a finset in Fin m, CycleTest(C,D,R,i) requires D(x,u) ≠ R(x) + i for every u in C and x in Fin m outside C. Here D is a two-label and R a one-label natural-valued function.

**Definition 1.21 (TailTest).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.TailTest`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.TailTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

TailTest(a,s,R,i) requires that if R < i and i % 2 = R % 2, then R + 2a ≤ i and 2s divides i − R − 2a, with natural-number arithmetic.

**Definition 1.22 (MixedTests).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.MixedTests`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.MixedTests` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

MixedTests(C,D,R,a,s,i) requires both CycleTest(C,D,R,i) and TailTest(a,s,R(u),i) for every u in C.

**Theorem 1.23 (mixedTests_on_prefix_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mixedTests_on_prefix_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mixedTests_on_prefix_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If 1 ≤ a ≤ n, 0 < s and L ≤ heightBound(n,a,s), every k < L passes MixedTests at height(a,s,k) exactly when both mixed observer conditions hold. For each u in C and i in selectedTail(n,a,s,L), any x in Fin m with D(x,u) = R(x) + (i.val + 1) must belong to C, and any j in Fin n with i.val + 1 = R(u) + 2 · (j.val + 1) must belong to selectedTail(n,a,s,L).

**Definition 1.24 (firstFailure).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.firstFailure`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.firstFailure` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a decidable predicate pass on the naturals, firstFailure(N,pass) is Finset.min′ of the failing indices in Finset.range(N) together with the sentinel N.

**Definition 1.25 (longestPrefix).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

longestPrefix(C,D,R,n,a,s) is firstFailure with bound heightBound(n,a,s) and predicate k ↦ MixedTests(C,D,R,a,s,height(a,s,k)).

**Theorem 1.26 (longestPrefix_spec).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The length returned by longestPrefix is at most heightBound(n,a,s). All earlier indices pass the mixed tests, and the index at that length fails if it is below heightBound(n,a,s).

**Theorem 1.27 (le_longestPrefix_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.le_longestPrefix_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.le_longestPrefix_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

L ≤ longestPrefix(C,D,R,n,a,s) exactly when L ≤ heightBound(n,a,s) and every index k < L passes MixedTests(C,D,R,a,s,height(a,s,k)).

**Theorem 1.28 (Counting the consecutive passing indices).**

$$\forall (m: \mathbb{N}), \forall (C: \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)), \forall (D: \operatorname{Fin}\left(m\right) \to \left(\operatorname{Fin}\left(m\right) \to \mathbb{N}\right)), \forall (R: \operatorname{Fin}\left(m\right) \to \mathbb{N}), \forall (n, a, s: \mathbb{N}), \operatorname{longestPrefix}\left(C, D, R, n, a, s\right) = \sum_{j \in \operatorname{Finset.range}\left(\operatorname{heightBound}\left(n, a, s\right)\right)} \prod_{k \in \operatorname{Finset.range}\left(j + 1\right)} \operatorname{ite}\left(\operatorname{MixedTests}\left(C, D, R, a, s, \operatorname{height}\left(a, s, k\right)\right), 1, 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix_eq_sum_prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Fix a set C of cycle labels in Fin m, a function D from pairs of labels to natural numbers, and a natural-valued function R on cycle labels. For natural n, a and s, set N = 1 + (n − a) / s using natural-number subtraction and division. At height h = a + ks let P(k) indicate that both mixed tests pass. The cycle test requires D(x,u) ≠ R(x) + h for every u in C and x outside C. The tail test requires h ≥ R(u) + 2a and 2s to divide h − R(u) − 2a for every u in C for which h exceeds R(u) and has the same parity as R(u).

The prefix length is the sum over 0 ≤ j < N of the product of P(k) over 0 ≤ k ≤ j. If the first failure is at index L, the product is one exactly for j < L, since every later product includes the failing factor. If every test passes, all N products contribute one. When 1 ≤ a ≤ n and s > 0, the bound N counts the progression terms of heights from 1 through n.

The definitions in FiniteCandidates take a finset of indices and a map candidate from indices to finsets of elements with decidable equality.

**Definition 1.29 (maximalCandidates).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.maximalCandidates`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.maximalCandidates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

maximalCandidates filters the distinct members of indices.image(candidate) to those with no strict superset in that image.

**Definition 1.30 (extensionCount).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.extensionCount`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.extensionCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

extensionCount at i sums one over each j in indices with candidate(i) ⊆ candidate(j) and card(candidate(i)) < card(candidate(j)), and zero over the other indices.

**Definition 1.31 (candidateOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateOrders`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

candidateOrders is the image of maximalCandidates under Finset.card.

**Theorem 1.32 (mem_candidateOrders_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mem_candidateOrders_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mem_candidateOrders_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

A natural number k is in candidateOrders exactly when some i in indices has extensionCount zero and card(candidate(i)) = k.

**Definition 1.33 (arithmeticNumber).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.arithmeticNumber`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.arithmeticNumber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

arithmeticNumber is Finset.min′ of candidateOrders when that finset is nonempty and is zero otherwise.

**Definition 1.34 (zeroIndicator).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.zeroIndicator`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.zeroIndicator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For b in ℕ, zeroIndicator(b) = Nat.div(1,1 + b).

**Definition 1.35 (levelCount).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.levelCount`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.levelCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

levelCount at k sums over i in indices. The summand is zeroIndicator of extensionCount at i when card(candidate(i)) ≤ k, and zero otherwise.

**Definition 1.36 (outerFormula).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.outerFormula`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.outerFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

outerFormula at n is one plus the sum of zeroIndicator(levelCount(k)) over k in Finset.Icc(1,n).

**Definition 1.37 (TailIncluded).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.TailIncluded`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.TailIncluded` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

TailIncluded(a,s,L,b,t,M) holds when L = 0. The other branch requires 0 < M, b ≤ a, height(a,s,L − 1) ≤ height(b,t,M − 1), t dividing a − b, and either L = 1 or t dividing s.

**Definition 1.38 (prefixCandidate).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.prefixCandidate`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.prefixCandidate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For C a finset in Fin m, prefixCandidate(n,C,a,s,L) is the disjoint sum of C and selectedTail(n,a,s,L).

**Theorem 1.39 (prefixCandidate_card).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.prefixCandidate_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.prefixCandidate_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If 0 < s and every k < L satisfies 1 ≤ height(a,s,k) ≤ n, then card(prefixCandidate(n,C,a,s,L)) = card(C) + L.

**Theorem 1.40 (maximalOrders_eq_candidateOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.maximalOrders_eq_candidateOrders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.maximalOrders_eq_candidateOrders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained in an indexed candidate on Vertex(m,n). Then maximalOrders(m,n) equals candidateOrders coerced to a set.

**Theorem 1.41 (isLeast_maximalOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.isLeast_maximalOrders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.isLeast_maximalOrders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained in an indexed candidate. Then arithmeticNumber is the least element of maximalOrders(m,n).

**Theorem 1.42 (arithmeticNumber_eq_outerFormula).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.arithmeticNumber_eq_outerFormula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.arithmeticNumber_eq_outerFormula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained in an indexed candidate. If arithmeticNumber is at most n + 1, it equals outerFormula at n.

**Theorem 1.43 (An arithmetic sum for strict extensions).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.extensionCount_eq_arithmetic_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.extensionCount_eq_arithmetic_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Let indices be a finite set of indices of any type. Each i in indices specifies a set C(i) of labels in Fin m and the first Lᵢ terms of a tail progression with start aᵢ and positive step sᵢ. Assume that every selected height lies between 1 and n. The candidate is the disjoint union of its cycle part and tail labels, so its weight is |Cᵢ| + Lᵢ.

For i in indices, sum over j in indices the product of three indicators. They test whether the weight at j exceeds the weight at i, whether C(i) ⊆ C(j), and whether TailIncluded holds. The sum equals FiniteCandidates.extensionCount at i for the prefixCandidate realizations, which counts indices whose candidates strictly contain the candidate at i. Two indices realizing the same strict superset each contribute one.

The tail test always passes when Lᵢ = 0. For Lᵢ > 0 it requires Lⱼ > 0, aⱼ ≤ aᵢ, and the last height at i to be at most the last height at j. It also requires sⱼ to divide aᵢ − aⱼ, and if Lᵢ > 1 it requires sⱼ to divide sᵢ. The last height of a nonempty prefix at i is aᵢ + sᵢ(Lᵢ − 1).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CandidateIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CycleTest`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.MixedTests`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.TailIncluded`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.TailTest`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.admissibleCycleParts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.arithmeticNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.arithmeticNumber_eq_outerFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices_nonempty`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateLength`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateTailParameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_isDDD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_prefix_valid`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.cycleResiduePart`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_candidate_superset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_maximal_candidate_card_tail_add_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.extensionCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.extensionCount_eq_arithmetic_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.firstFailure`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.height`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.heightBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.index_lt_heightBound_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.isLeast_maximalOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.le_longestPrefix_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.levelCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix_eq_sum_prod`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.longestPrefix_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.maximalCandidates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.maximalOrders_eq_candidateOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mem_candidateOrders_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mem_selectedTail_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.mixedTests_on_prefix_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.outerFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.prefixCandidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.prefixCandidate_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.selectedTail`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.selectedTail_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.zeroIndicator`
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/NativeClosure](NativeClosure.md)
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover](NativeCycleCover.md)
