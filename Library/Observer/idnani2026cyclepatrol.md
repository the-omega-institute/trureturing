---
bibkey: idnani2026cyclepatrol
authors: Kiyan Idnani
year: 2026
title: "Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks"
doi: 10.48550/arXiv.2610.15115
url: https://arxiv.org/html/2610.15115v1#S6.I1.i5
claim: "Section 6.2 asks for a deterministic schedule minimizing expected cover time for the time-dependent walk on a cycle."
strata_touched:
  - D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum
license: citation-only
triage: anchor
---

# Idnani on last coverage and cycle patrol

## Verified locator

Section 2.1 starts the nearest-neighbour walk at 0 on the n-vertex cycle
for n ≥ 3. At time t it moves clockwise with probability p(t), given by
a deterministic schedule known in advance. For each admissible schedule
there is a constant c > 0 with c ≤ p(t) ≤ 1 − c for every t.
Section 2.2 defines cover time as the first time all vertices have been
visited. On the independent Bernoulli step law, this is a nonnegative
random variable with values in the extended natural numbers.
[Walk model](https://arxiv.org/html/2610.15115v1#S2.SS1) ·
[Cover time](https://arxiv.org/html/2610.15115v1#S2.SS2)

The “Optimal patrol schedule design” item in §6.2 asks to minimize
expected cover time or to minimize maxₖ P(L = k), where L is the
last-coverage vertex.
Corollary 4.5 proves uniformity of the final discovery vertex under
symmetric transitions. Corollary 4.8 gives the exact time-dependent
last-coverage series, and Algorithm 1 gives its truncation error bound.
[Uniform last-coverage distribution](https://arxiv.org/html/2610.15115v1#S4.Thmtheorem5) ·
[DOI](https://doi.org/10.48550/arXiv.2610.15115) ·
[Versioned question](https://arxiv.org/html/2610.15115v1#S6.I1.i5)

Step 2 of Proof 4.9 uses the probability of an all-clockwise block of n
steps, at least cⁿ, to obtain a geometric tail bound and finite expected
cover time under the paper’s uniform margin assumption.
[Proof 4.9](https://arxiv.org/html/2610.15115v1#S4.Thmtheorem9)
