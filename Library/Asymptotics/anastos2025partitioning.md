---
bibkey: anastos2025partitioning
authors: Michael Anastos, Oliver Cooley, Mihyun Kang, Matthew Kwan
year: 2025
title: Partitioning problems via random processes
doi: 10.1112/jlms.70010
url: https://arxiv.org/abs/2307.06453v2
claim: "Theorem 1.4 gives approximate internal and external bisections in all sufficiently large graphs of fixed bounded maximum degree."
strata_touched:
  - D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic
license: citation-only
triage: anchor
---

# Partitioning problems via random processes

## Verified locator

Theorem 1.4 appears in §1.4 on PDF page 3 of the author preprint (arXiv v2),
with its proof in §9 on pages 29–30. The journal version has the same theorem
on PDF page 5 and its §9 proof on pages 41–42.

For every fixed integer d and positive error, all but finitely many graphs
of maximum degree at most d have an almost-internal bisection, and all but
finitely many have an almost-external bisection. The internal witness has at
most the error times the order vertices with fewer than half their neighbors
on their own side. A bisection has equal class sizes at even order. Connectivity
is unrestricted. The v2 author PDF SHA-256 is
daff42e20fcde60a6d0447770dbb58cb7965d31ad2b7e10436b825c87fef9394.
The journal PDF is available through the ISTA Research Explorer. The journal
citation is *Journal of the London Mathematical Society* 110(6), e70010 (2024).
[Author preprint record](https://arxiv.org/abs/2307.06453v2) ·
[Author PDF, Theorem 1.4](https://arxiv.org/pdf/2307.06453v2#page=3) ·
[Journal DOI](https://doi.org/10.1112/jlms.70010) ·
[Publisher record](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms.70010) ·
[ISTA record](https://research-explorer.ista.ac.at/record/18583) ·
[Journal PDF, Theorem 1.4](https://research-explorer.ista.ac.at/download/18583/18639/2024_JournLondonMathSoc_Anastos.pdf#page=5)

## Cubic specialization

For degree three, having at least half one's neighbors on the same side
means having at most one crossing neighbor. The theorem therefore gives
one order threshold for every simple cubic graph, including disconnected
graphs, and a bisection with at most a prescribed fraction of exceptional
vertices. The glove-number argument uses this cubic specialization as
the explicit Lean proposition ApproximateInternalBisection.

## Drift estimate in the proof

In §9 let X_t count crossing edges and Z_t count noninternal vertices.
For independent flips of noninternal vertices with probability p, the
simultaneous-flip correction is bounded by p²dZ_t. Each crossing edge
whose two endpoints flip contributes at most two to the correction, and
there are at most dZ_t/2 such candidate edges. Taking p=1/(2d) for d=3
gives conditional drift at most −pZ_t/2. Summing at least 8d²/ε rounds
yields a fixed time with expected Z_t at most εn/4. Markov's inequality
gives probability at least one half of Z_t at most εn/2. At a fixed time
the part size concentrates by bounded differences and color symmetry,
since changing one vertex's random inputs can affect only a bounded-radius
neighborhood. With probability tending to one the part size is within
εn/(2(d+1)) of n/2. At even order move at most that many vertices to
balance the classes, creating at most d+1 new noninternal vertices per
move. This establishes the needed uniform εn bound even with the larger
correction.
[Author proof of Theorem 1.4](https://arxiv.org/pdf/2307.06453v2#page=29) ·
[Journal proof of Theorem 1.4](https://research-explorer.ista.ac.at/download/18583/18639/2024_JournLondonMathSoc_Anastos.pdf#page=41)
