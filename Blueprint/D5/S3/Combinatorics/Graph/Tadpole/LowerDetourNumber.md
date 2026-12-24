# The Lower Detour Different-Distance Number of Tadpoles

## Abstract

The least order of an inclusion-maximal detour different-distance set in a tadpole.

Problem 4.3 (page 13) of Alsinai and Ahmed asks for the lower detour different-distance number of tadpoles. The graph tadpole(m,n) attaches the n-edge path c₀,t₁,…,tₙ at c₀ of the cycle Cₘ. Its vertex type Vertex(m,n) is the disjoint sum of Fin m and Fin n. A tail label j represents height tailHeight(j) = j.val + 1.

**Definition 1.1 (lowerNumber).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), \operatorname{lowerNumber}\left(m, n\right) = \operatorname{sInf}\left(\operatorname{maximalOrders}\left(m, n\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The infimum is taken in the natural numbers over the set of native maximal orders.

**Definition 1.2 (candidateWeight).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), \forall (i: \operatorname{CandidateIndex}\left(m\right)), \operatorname{candidateWeight}\left(n, i\right) = \operatorname{Finset.card}\left(\operatorname{CandidateIndex.cycle}\left(i\right)\right) + \operatorname{candidateLength}\left(n, i\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.candidateWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The weight adds the cardinality of the cycle part to the length of the selected tail prefix.

**Definition 1.3 (candidateExtensionCount).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), \forall (i: \operatorname{CandidateIndex}\left(m\right)), \operatorname{candidateExtensionCount}\left(n, i\right) = \sum_{j \in \operatorname{candidateIndices}\left(m, n\right)} \operatorname{ite}\left(\operatorname{candidateWeight}\left(n, i\right) < \operatorname{candidateWeight}\left(n, j\right), 1, 0\right) \cdot \operatorname{ite}\left(\operatorname{CandidateIndex.cycle}\left(i\right) \subseteq \operatorname{CandidateIndex.cycle}\left(j\right), 1, 0\right) \cdot \operatorname{ite}\left(\operatorname{TailIncluded}\left(\operatorname{CandidateIndex.start}\left(i\right), \operatorname{CandidateIndex.step}\left(i\right), \operatorname{candidateLength}\left(n, i\right), \operatorname{CandidateIndex.start}\left(j\right), \operatorname{CandidateIndex.step}\left(j\right), \operatorname{candidateLength}\left(n, j\right)\right), 1, 0\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.candidateExtensionCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The three factors test strictly larger weight, cycle inclusion, and tail inclusion. Each qualifying index contributes one, including indices that realize the same superset.

**Definition 1.4 (retainedCandidateOrders).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), \operatorname{retainedCandidateOrders}\left(m, n\right) = \operatorname{Finset.image}\left(\operatorname{candidateWeight}\left(n\right), \operatorname{Finset.filter}\left(i \mapsto \operatorname{candidateExtensionCount}\left(n, i\right) = 0, \operatorname{candidateIndices}\left(m, n\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.retainedCandidateOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Filter candidateIndices by zero candidateExtensionCount and take the image under candidateWeight.

**Theorem 1.5 (Least maximal order).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), (3 \leq m \land 1 \leq n) \implies \operatorname{IsLeast}\left(\operatorname{maximalOrders}\left(m, n\right), \operatorname{lowerNumber}\left(m, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.isLeast_maximalOrders_lowerNumber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The detourDistance is the greatest edge length of a native simple walk between the two endpoints. On the cycle it is zero on the diagonal and m − min(δ,m − δ) for distinct labels at absolute difference δ. The Lean names are cycleDistance(x,u) and cycleDepth(u) = cycleDistance(0,u). Two tail heights i and j have distance |i − j|, and cᵤ and tᵢ have distance cycleDepth(u) + i. A simple walk cannot make an excursion through the sole attachment and return. The longer cycle arc and the unique path segment attain the bounds, and for mixed endpoints the two pieces meet only at c₀.

IsDDD characterizes a detour different-distance set as a nonempty proper vertex finset such that each outside vertex has pairwise distinct distances to the selected vertices. Equivalently, every observer tying two distinct selected vertices belongs to the finset. The set maximalOrders(m,n) consists of the cardinalities of DDD sets S for which every DDD superset U of S is contained in S. The IsLeast statement gives an attaining set and a lower bound for every inclusion-maximal native DDD set.

**Theorem 1.6 (Minimum over candidates with zero strict extensions).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), (3 \leq m \land 1 \leq n) \implies \operatorname{lowerNumber}\left(m, n\right) = \operatorname{Finset.min}'(\operatorname{retainedCandidateOrders}\left(m, n\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The family candidateIndices(m,n) consists of CandidateIndex records with fields cycle, start, and step. The cycle part C is a singleton, an opposite-parity pair on an even cycle, or a nonzero residue class r modulo an odd divisor q > 1 of m with m/q ≥ 3 and 1 ≤ r < q. For each C, take (a,s) = (0,1) for the empty tail or take 1 ≤ a ≤ n and 1 ≤ s ≤ n with s odd. Cycle midpoint closure forces equal odd gaps for three or more selections. Equal attachment depths force selection of the entire tail. This excludes the full cycle by properness and excludes the residue classes through 0 by a mixed tie outside the class.

At height h, MixedTests requires cycleDistance(x,u) ≠ cycleDepth(x) + h for every selected cycle label u and every unselected cycle label x. When h exceeds cycleDepth(u) and has the same parity, the tail test requires h ≥ cycleDepth(u) + 2a and 2s to divide h − cycleDepth(u) − 2a. These conditions put the forced observer at an earlier term of the progression.

The tail of candidate(n,i) contains the first candidateLength(n,i) terms of the progression. candidateLength is zero for start zero. Otherwise it sums over 0 ≤ j < heightBound(n,a,s) the product of the MixedTests indicators for 0 ≤ k ≤ j at heights a + ks, using cycleDistance and cycleDepth. TailPrefix.longestPrefix_eq_sum_prod identifies this sum with the first failing index, or the bound when every term passes.

Every candidate is DDD. Every native DDD set with a nonempty cycle part is contained in the candidate with the same cycle part and tail parameters, using step 1 for a singleton tail. Every tail-only DDD set is contained in the full attached path including c₀, which is the candidate indexed by ({0},1,1).

TailIncluded(a,s,L,b,t,M) holds if L = 0. Otherwise it requires M > 0, b ≤ a, height(a,s,L − 1) ≤ height(b,t,M − 1), t dividing a − b, and either L = 1 or t dividing s.

An index with zero candidateExtensionCount realizes a maximal native DDD set. Any strict native DDD superset would be contained in a candidate of strictly larger weight. Conversely, any candidate containing a native maximal set equals that set and has zero strict candidate extensions. Finset.min′ uses the nonemptiness proved by retainedCandidateOrders_nonempty.

**Theorem 1.7 (Existence of a retained candidate order).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), (3 \leq m \land 1 \leq n) \implies \operatorname{Finset.Nonempty}\left(\operatorname{retainedCandidateOrders}\left(m, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.retainedCandidateOrders_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The least native maximal order belongs to retainedCandidateOrders(m,n).

**Theorem 1.8 (Finite sum of zero indicators).**

$$\forall (m: \mathbb{N}), \forall (n: \mathbb{N}), (3 \leq m \land 1 \leq n) \implies \operatorname{lowerNumber}\left(m, n\right) = 1 + \sum_{k \in \operatorname{Finset.Icc}\left(1, n\right)} \operatorname{zeroIndicator}\left(\sum_{i \in \operatorname{candidateIndices}\left(m, n\right)} \operatorname{ite}\left(\operatorname{candidateWeight}\left(n, i\right) \leq k, 1, 0\right) \cdot \operatorname{zeroIndicator}\left(\operatorname{candidateExtensionCount}\left(n, i\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_indicatorSum` (`✓ std3`). ∎

*Resolves.* `Problems/alsinai-ahmed-tadpole-lower-detour-number` (proved) by `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_indicatorSum` and `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.isLeast_maximalOrders_lowerNumber` and `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_min`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alsinai-ahmed-tadpole-lower-detour-number","declaration_gid":"D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_indicatorSum","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alsinai-ahmed-tadpole-lower-detour-number","declaration_gid":"D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.isLeast_maximalOrders_lowerNumber","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alsinai-ahmed-tadpole-lower-detour-number","declaration_gid":"D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_min","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a natural number b, zeroIndicator(b) is Nat.div(1,1 + b), equal to 1 when b = 0 and to 0 otherwise. The inner sum counts indices with zero candidateExtensionCount and candidateWeight at most k. Several indices can represent the same candidate. Only positivity of the inner sum matters, and it holds exactly when some maximal order is at most k.

The full attached path including c₀ is maximal and has order n + 1. By the cycle classification, a strict DDD extension could only add one odd cycle label on an even cycle. If its shorter arc from c₀ has length r ≥ 3, the vertex at position (r + 1)/2 along that arc ties the added vertex and t₁. If r = 1, the vertex two steps from c₀ through the added vertex gives the tie. Both observers lie outside the proposed extension. Thus the outer sum counts all positive integers below the minimum, within the inclusive range 1 through n.

The tadpole(9,5) has lower detour different-distance number three by the minimum formula, since the index ({3},4,1) realizes {c₃,t₄,t₅} with zero strict extensions and every index of weight below three has a strict candidate extension.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.candidateExtensionCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.candidateWeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.isLeast_maximalOrders_lowerNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_indicatorSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.lowerNumber_eq_min`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.retainedCandidateOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber.retainedCandidateOrders_nonempty`
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage](CandidateCoverage.md)
