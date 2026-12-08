# Counting Strict Candidate Extensions

## Abstract

Strict extensions of tadpole candidates are counted by finite arithmetic tests.

The definitions in FiniteCandidates take a finset of indices and a map candidate from indices to finsets of elements with decidable equality.

**Definition 1.1 (maximalCandidates).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.maximalCandidates`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.maximalCandidates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

maximalCandidates filters the distinct members of indices.image(candidate) to those with no strict superset in that image.

**Definition 1.2 (extensionCount).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.extensionCount`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.extensionCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

extensionCount at i sums one over each j in indices with candidate(i) ⊆ candidate(j) and card(candidate(i)) < card(candidate(j)), and zero over the other indices.

**Definition 1.3 (candidateOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.candidateOrders`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.candidateOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

candidateOrders is the image of maximalCandidates under Finset.card.

**Theorem 1.4 (mem_candidateOrders_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.mem_candidateOrders_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.mem_candidateOrders_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

A natural number k is in candidateOrders exactly when some i in indices has extensionCount zero and card(candidate(i)) = k.

**Definition 1.5 (arithmeticNumber).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.arithmeticNumber`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.arithmeticNumber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

arithmeticNumber is Finset.min′ of candidateOrders when that finset is nonempty and is zero otherwise.

**Definition 1.6 (zeroIndicator).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.zeroIndicator`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.zeroIndicator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For b in ℕ, zeroIndicator(b) = Nat.div(1,1 + b).

**Definition 1.7 (levelCount).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.levelCount`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.levelCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

levelCount at k sums over i in indices. The summand is zeroIndicator of extensionCount at i when card(candidate(i)) ≤ k, and zero otherwise.

**Definition 1.8 (outerFormula).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.outerFormula`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.outerFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

outerFormula at n is one plus the sum of zeroIndicator(levelCount(k)) over k in Finset.Icc(1,n).

**Definition 1.9 (TailIncluded).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.TailIncluded`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.TailIncluded` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

TailIncluded(a,s,L,b,t,M) holds when L = 0. The other branch requires 0 < M, b ≤ a, height(a,s,L − 1) ≤ height(b,t,M − 1), t dividing a − b, and either L = 1 or t dividing s.

**Definition 1.10 (prefixCandidate).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.prefixCandidate`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.prefixCandidate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For C a finset in Fin m, prefixCandidate(n,C,a,s,L) is the disjoint sum of C and selectedTail(n,a,s,L).

**Theorem 1.11 (prefixCandidate_card).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.prefixCandidate_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.prefixCandidate_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If 0 < s and every k < L satisfies 1 ≤ height(a,s,k) ≤ n, then card(prefixCandidate(n,C,a,s,L)) = card(C) + L.

**Theorem 1.12 (maximalOrders_eq_candidateOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.maximalOrders_eq_candidateOrders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.maximalOrders_eq_candidateOrders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained in an indexed candidate on Vertex(m,n). Then maximalOrders(m,n) equals candidateOrders coerced to a set.

**Theorem 1.13 (isLeast_maximalOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.isLeast_maximalOrders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.isLeast_maximalOrders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained in an indexed candidate. Then arithmeticNumber is the least element of maximalOrders(m,n).

**Theorem 1.14 (arithmeticNumber_eq_outerFormula).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.arithmeticNumber_eq_outerFormula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.arithmeticNumber_eq_outerFormula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained in an indexed candidate. If arithmeticNumber is at most n + 1, it equals outerFormula at n.

**Theorem 1.15 (An arithmetic sum for strict extensions).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.extensionCount_eq_arithmetic_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.extensionCount_eq_arithmetic_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Let indices be a finite set of indices of any type. Each i in indices specifies a set C(i) of labels in Fin m and the first Lᵢ terms of a tail progression with start aᵢ and positive step sᵢ. Assume that every selected height lies between 1 and n. The candidate is the disjoint union of its cycle part and tail labels, so its weight is |Cᵢ| + Lᵢ.

For i in indices, sum over j in indices the product of three indicators. They test whether the weight at j exceeds the weight at i, whether C(i) ⊆ C(j), and whether TailIncluded holds. The sum equals FiniteCandidates.extensionCount at i for the prefixCandidate realizations, which counts indices whose candidates strictly contain the candidate at i. Two indices realizing the same strict superset each contribute one.

The tail test always passes when Lᵢ = 0. For Lᵢ > 0 it requires Lⱼ > 0, aⱼ ≤ aᵢ, and the last height at i to be at most the last height at j. It also requires sⱼ to divide aᵢ − aⱼ, and if Lᵢ > 1 it requires sⱼ to divide sᵢ. The last height of a nonempty prefix at i is aᵢ + sᵢ(Lᵢ − 1).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.TailIncluded`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.arithmeticNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.arithmeticNumber_eq_outerFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.candidateOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.extensionCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.extensionCount_eq_arithmetic_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.isLeast_maximalOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.levelCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.maximalCandidates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.maximalOrders_eq_candidateOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.mem_candidateOrders_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.outerFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.prefixCandidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.prefixCandidate_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.zeroIndicator`
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/NativeClosure](NativeClosure.md)
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/TailPrefix](TailPrefix.md)
