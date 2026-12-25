---
bibkey: ashurietal2024ef2x
authors: Arash Ashuri, Vasilis Gkatzelis, and Alkmini Sgouritsa
year: 2025
title: EF2X Exists for Four Agents
doi: null
url: https://arxiv.org/abs/2412.00254v2
claim: "Theorem 3.1 establishes existence of a complete EF2X allocation for four agents with cancelable valuations."
strata_touched:
  - D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo
license: citation-only
triage: anchor
---

# EF2X existence for at most four agents

## Verified locator

https://arxiv.org/abs/2412.00254v2

Version 2 was posted on 19 April 2025. Theorem 3.1 on page 5 gives the
four-agent result. Section 4, Theorem 4.1, gives the three-agent algorithm.
The Lean4Human statement is the additive existence result cited on page 24
of Amanatidis, Korfiati, Matiatos and Voudouris, arXiv:2612.02868v1.
[Original theorem](https://arxiv.org/pdf/2412.00254v2#page=5)
[Citing edition](https://arxiv.org/pdf/2612.02868v1#page=24)

## Formal correspondence

For four agents, Theorem 3.1 proves the existence of a complete allocation
that is envy-free after removing any two goods from a compared bundle.
Theorem 4.1 gives a polynomial-time EF2X algorithm for three agents. The Lean theorem applies to
nonnegative additive real valuations, which satisfy the cancelability
hypothesis of the paper. [Version 2](https://arxiv.org/pdf/2412.00254v2)

A total assignment maps each good to exactly one of the agents. The
deletion set has cardinality two or the full size of the compared bundle,
whichever is smaller. The comparison then uses the observing agent's sum
on both sides. This covers empty bundles and zero-valued goods.
[Lean4Human frozen proposition](https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/blob/ec6315aa953b0cb293f93997f44aac920f1920ce/lean/targets/proposition/Target.lean)

The Lean development adapts the additive extremal proof shared by
AlyciaBHZ under CC BY 4.0 on 22 December 2026. The proof uses the
threshold-bisection idea supplied by chronoai-shining in the same discussion and combines it with
Hall matching and cardinality-preserving exchanges. The Lean terms were
written independently for the formalization.
[Public argument](https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671)
[Threshold bisection](https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7947496398)
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
