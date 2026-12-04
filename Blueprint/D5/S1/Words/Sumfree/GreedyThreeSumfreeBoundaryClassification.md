# Exact periodicity of the three-seed boundary family

## Abstract

The strict boundary family has an exact range and least periodic parameters.

Conjecture 4 in [arXiv:2609.16843v2, Section 1, printed p. 3](https://arxiv.org/pdf/2609.16843v2#page=3) concerns the strict greedy sequences with seeds 1, d−1, and 2d−1 for d at least 3. It asserts eventual periodicity for every d at least 3 and proposes the least parameters (d+3, d, 8d−1) except at d = 3 and d = 5. The classification proves periodicity throughout the family and computes the corrected minima. The general folklore conjecture is Conjecture 4 in v1 and Conjecture 5 in v2. At d = 4 the printed parameters are (7, 4, 31), while the least parameters are (7, 3, 27). The shift 31 fails at arbitrarily large positions. For every j ≥ 0, 29 + 27j is present and 60 + 27j is absent. The three tail residues modulo 27 are 2, 8, and 9, whereas 60 has residue 6. Every positive eventual shift is a multiple of 27. For d ≥ 6, the least shift 8d−3 also fails to divide the printed shift 8d−1. [Earlier d = 4 counterexample](https://github.com/the-omega-institute/trureturing/issues/37695)

**Definition 1.1 (First differences).**

$$\forall s : \mathbb{N} \to \mathbb{N}, \forall i : \mathbb{N}, \operatorname{gap}\left(s, i\right) = s\left(i + 1\right) - s\left(i\right)$$

*Formalization.* `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.gap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

Index zero is the difference between the first and second entries.

**Definition 1.2 (All positive periods and gap onsets).**

$$\forall A : \mathbb{N} \to Prop, \forall k p m : \mathbb{N}, \operatorname{ExactPeriods}\left(A, k, p, m\right) \Leftrightarrow (0 < k \land 0 < p \land 0 < m \land (\exists s : \mathbb{N} \to \mathbb{N}, \operatorname{StrictMono}\left(s\right) \land (\forall z : \mathbb{N}, A\left(z\right) \Leftrightarrow (\exists i : \mathbb{N}, s\left(i\right) = z)) \land (\forall K P : \mathbb{N}, 0 < P \implies ((\forall i : \mathbb{N}, K \le i \implies \operatorname{gap}\left(s, i + P\right) = \operatorname{gap}\left(s, i\right)) \Leftrightarrow (k \le K \land p \mid P))) \land (\forall q : \mathbb{N}, 0 < q \implies ((\exists N : \mathbb{N}, \operatorname{PeriodFrom}\left(A, q, N\right)) \Leftrightarrow m \mid q)) \land (\forall i : \mathbb{N}, k \le i \implies s\left(i + p\right) = s\left(i\right) + m)))$$

*Formalization.* `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.ExactPeriods` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

An increasing enumeration of the range has period P from gap index K precisely when K is at least k and p divides P, for every positive P. A positive shift q eventually preserves membership precisely when m divides q. From entry index k, advancing by p entries increases the value by m.

**Definition 1.3 (The initial entries and repeated blocks).**

$$\forall d z : \mathbb{N}, \operatorname{correctedRange}\left(d, z\right) \Leftrightarrow z \in \operatorname{C}\left(d\right)$$

*Formalization.* `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.correctedRange` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

Write C(d) for the following set. For d at least 6 the head is {1,d−1,4d−1} together with the closed interval [2d−1,3d−2]. The tail contains every positive-index translate of [2d−2,3d−3] by multiples of 8d−3. In the three exceptional cases the head is followed by every nonnegative translate of the listed first block by its modulus.

For d = 3 the head is 1, 2, 5, 6, 7 and the first block is 11. For d = 4 the head is 1, 3, 7, 8, 9, 10, 15 and the first block is 29, 35, 36. For d = 5 the head is 1, 4, 9, 10, 11, 12, 13, 19, 37, 45, 46, 72, 79 and the first block is 80, 81, 114, 115, 116, 123, 149, 150, 158, 176.

**Definition 1.4 (Least first-difference preperiod).**

$$\forall d : \mathbb{N}, \operatorname{preperiod}\left(d\right) = \operatorname{k}\left(d\right)$$

*Formalization.* `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.preperiod` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

Write k(d) for 5 at d = 3, 13 at d = 5, and d+3 otherwise.

**Definition 1.5 (Least first-difference period).**

$$\forall d : \mathbb{N}, \operatorname{period}\left(d\right) = \operatorname{p}\left(d\right)$$

*Formalization.* `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.period` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

The values of p(d) at d = 3, 4, 5 are respectively 1, 3, 10. For d at least 6 the value is d.

**Definition 1.6 (Least characteristic modulus).**

$$\forall d : \mathbb{N}, \operatorname{leastModulus}\left(d\right) = \operatorname{m}\left(d\right)$$

*Formalization.* `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.leastModulus` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

The values of m(d) at d = 3, 4, 5 are respectively 5, 27, 104. For d at least 6 the value is 8d−3.

**Theorem 1.7 (The exact strict greedy classification).**

$$\forall d : \mathbb{N}, 3 \le d \implies ((\forall z : \mathbb{N}, \operatorname{S}\left(1, d - 1, d\right)\left(z\right) \Leftrightarrow \operatorname{correctedRange}\left(d, z\right)) \land \operatorname{ExactPeriods}\left(\operatorname{S}\left(1, d - 1, d\right), \operatorname{preperiod}\left(d\right), \operatorname{period}\left(d\right), \operatorname{leastModulus}\left(d\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.classification` (`✓ std3`). ∎

*Resolves.* `Problems/van-berkel-bosma-2609-16843v2-conjecture-4-eventual-periodicity` (proved) by `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.classification`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"van-berkel-bosma-2609-16843v2-conjecture-4-eventual-periodicity","declaration_gid":"D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.classification","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Daan van Berkel, Wieb Bosma (2026). *On t-sumfree sequences*. DOI: [10.48550/arXiv.2609.16843](https://doi.org/10.48550/arXiv.2609.16843). URL: <https://arxiv.org/html/2609.16843v1>.

*Commentary.*

Above the third seed, sums of three distinct members fill precisely the complement of the proposed range. For d at least 6, triples in the head give the initial gaps. Two head terms plus one tail term cover every later gap, and sums with more tail terms stay in those gaps. In the small cases, finite witnesses for omitted values extend by shifting the largest tail summand. The unique largest gap fixes its phase under every eventual gap period. The preceding gap differs from the corresponding cyclic gap and excludes every earlier onset. A membership shift carries consecutive entries to consecutive entries and hence induces a gap period. The proved claim refers to the eventual-periodicity clause of Conjecture 4. Taking q = m in ExactPeriods gives a positive eventual membership shift for each d ≥ 3.

## References

- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.ExactPeriods`
- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.classification`
- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.correctedRange`
- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.gap`
- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.leastModulus`
- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.period`
- Truth anchor: `D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification.preperiod`
- Dependency: [D5/S1/Words/Sumfree/GreedyThreeSumfreeGeneralFamily](GreedyThreeSumfreeGeneralFamily.md)
