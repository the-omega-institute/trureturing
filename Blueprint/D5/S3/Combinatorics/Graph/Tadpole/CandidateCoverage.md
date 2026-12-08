# Soundness and Coverage of Tadpole Candidates

## Abstract

The finite arithmetic candidates are detour different-distance sets and cover every such set under inclusion.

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

candidateLength(n,i) is zero if i.start = 0. Otherwise it is longestPrefix(i.cycle,cycleDistance,cycleDepth,n,i.start,i.step).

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

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.CandidateIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.admissibleCycleParts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateIndices_nonempty`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateLength`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidateTailParameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_isDDD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.candidate_prefix_valid`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.cycleResiduePart`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_candidate_superset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.exists_maximal_candidate_card_tail_add_one`
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates](MaximalCandidates.md)
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover](NativeCycleCover.md)
