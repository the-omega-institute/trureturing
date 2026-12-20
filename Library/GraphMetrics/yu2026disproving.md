---
bibkey: yu2026disproving
authors: Tianxing Yu
year: 2026
title: "Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds"
doi: null
url: https://arxiv.org/abs/2612.24508v1
claim: "Question 5.2 asks whether the exact vertex-weighted burning ceiling holds for fixed maximum delays 2, 3 and 4 or whenever the maximum delay is O(n^(1/3))."
strata_touched:
  - D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation
license: citation-only
triage: anchor
---

# Tighter bounds for vertex-weighted graph burning

## Verified locator

[arXiv version 1](https://arxiv.org/abs/2612.24508v1)

- Conjecture 1.1 on p. 2 gives the ceiling bound for connected vertex-weighted graphs. Theorem 1.3 on pp. 2–3 gives the two-arm lower bound. [Version 1, p. 2](https://arxiv.org/pdf/2612.24508v1#page=2)
- Proposition 2.1 on pp. 3–4 characterizes uniform-delay burning by walk balls. Section 3.2 and Lemma 3.1 on pp. 5–6 give the tree, the terminal-pair set, and its short-ball bound. [Version 1, §3.2](https://arxiv.org/pdf/2612.24508v1#page=5)
- Question 5.2 on p. 10 asks separately about maximum delays 2, 3 and 4 and the cubic-root growth scale. [Version 1, p. 10](https://arxiv.org/pdf/2612.24508v1#page=10)

## Parameter choice

Theorem 1.3 uses \(s=\lfloor(2q-1)W/4\rfloor+1\) core vertices and supplies \(b_W\ge qW+1\). At \(W=2q+1\) its core count is \(s=q^2\). The order then satisfies \(nW=(qW)^2\), so the published lower bound exceeds the exact ceiling. The further condition \(W>4(2q+1)\) in Theorem 1.3(b) pertains to its additive estimate. The cubic-root specialization uses the general lower bound in the first sentence of Theorem 1.3.

## Related literature

The v1 note [Vertex-Weighted Graph Burning](abdolimasinan2026vertexweighted.md) supplies the original activation model. The search recorded in #45100 covered both primary versions, their version histories, a targeted arXiv and web search, and existing project material. No matching published cubic-root resolution was found in that recorded search. [Preregistration #45100](https://github.com/the-omega-institute/trureturing/issues/45100)
