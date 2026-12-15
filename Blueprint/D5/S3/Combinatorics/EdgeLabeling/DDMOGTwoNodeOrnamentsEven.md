# Minimum count for two-node ornaments of length 2m with odd m

## Abstract

The least cycle count for two-node ornaments of length twice an odd integer.

**Theorem 1.1 (Question 1.9 at L = 2m for odd m ≥ 3 and s = 2).**

$$\forall m \in Nat,\; \left(3 \le m \land \operatorname{Odd}\left(m\right)\right) \Rightarrow \operatorname{IsLeast}\left(\{p \in \mathbb{N} \mid 2 m \in \operatorname{TwoNodeLengths}\left(p\right)\}, 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-two-node-even-count` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-two-node-even-count","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

For a fixed odd m ≥ 3, the feasible counts p are those with 2m ∈ TwoNodeLengths(p). The p disjoint directed cycles use the consecutive new labels above the order n of a finite oriented DDM base with its specified labeling. The unshifted weighted sum retains both original arc sets and labelings and uses exactly two base attachment vertices. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>

The internal weight at each cycle vertex is its predecessor label minus its successor label. At each of the two nonzero magnitudes, the positive and negative sides must have equal label sums. Zero cycles provide no attachment vertices. For one cycle the total label sum is 2mn + m(2m + 1), which is odd because m is odd. Summing the two signed balances would make the total even.

Use the edgeless base labeled 1 and 2. Let z list the odd offsets in 0 through m − 1 in increasing order, followed by the even offsets in decreasing order. In the first cycle, put offset z(j) at position 2j and offset m + z(j) at its reflected position 2m − 1 − 2j, with each offset added to n + 1. At position 2j + 1 the internal weight is z(j) − z(j + 1) with indices taken cyclically. Its magnitude is 1 at the turn and wrap and 2 within either run. At the reflected position, predecessor and successor are exchanged and their offsets both increase by m. The weight is therefore negated, giving equal counts of the two signs at each magnitude.

Shift the first cycle's labels by 2m and reverse its orientation to obtain the second cycle. The shift leaves weights unchanged and reversal negates them. At magnitude k, let P and N be the first cycle's positive and negative label sums and let c be their common vertex count. Each sign side then sums to P + N + 2mc across both cycles. The two cycles use every label from n + 1 through n + 4m once. The weighted-sum correspondence realizes the two attachments at base labels 1 and 2.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments](DDMOGThreeNodeOrnaments.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments](DDMOGTwoNodeOrnaments.md)
