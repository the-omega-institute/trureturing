---
bibkey: sanders2026agentresolved
authors: Barry C. Sanders
year: 2026
title: Agent-resolved certification of quantum teleportation
doi: null
url: https://arxiv.org/abs/2612.02934v1
claim: "The four-message tetrahedral test certifies independent agent use and an entangled resource above the 2/3 threshold."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Linear ranks of corrected teleportation branches

Sanders defines separate sender, receiver and resource alternatives in
the four-message qubit teleportation game. The tetrahedral average
equals the Haar-average fidelity of the sum of the corrected branch
maps. [Sections II–III](https://arxiv.org/html/2612.02934v1#S2)

Let p be a corrected branch's subnormalized Choi trace, f its Bell
overlap and s its minimum singular value on the qubit matrix space.
For f≥p/2, complete positivity gives s≥(√f−√(p−f))². If s≤ηp on every
branch, the sharp tetrahedral acceptance is (2+√(η(2−η)))/3.
At η=0, the sharp score with at most k invertible branches is
2/3+k/12. Those branches have full linear rank in both the sender
and receiver maps on the same outcome.

For 0<η<1, set c=√(η(2−η)). At most k branches exceeding ηp gives the
upper bound (2+c)/3+k(1−c)/12. Equality for k≥1 reduces to an orthonormal
Choi basis with k maximally entangled vectors and concurrence c on the
others. The bound is attained for k=2, and for k=1 exactly when c≥1/3.
For k=3 it is strict at every interior threshold. The exact scores in
the strict regimes remain open. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1354)
