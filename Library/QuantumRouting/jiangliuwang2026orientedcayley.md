---
bibkey: jiangliuwang2026orientedcayley
authors: Ming Jiang, Xiaogang Liu, Jing Wang
year: 2026
title: "Perfect state transfer in oriented abelian Cayley graphs"
doi: 10.48550/arXiv.2612.14991
url: https://arxiv.org/abs/2612.14991v1
claim: "Section 7(ii) asks whether an oriented Cayley graph on a nonabelian group admits multiple state transfer on a transfer set of size greater than four."
strata_touched:
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness
license: citation-only
triage: anchor
---

# Perfect state transfer in oriented abelian Cayley graphs

Ming Jiang, Xiaogang Liu and Jing Wang study perfect state transfer on
oriented Cayley graphs over finite abelian groups. The real skew adjacency
has entry +1 at row x, column y for an arc x → y, entry −1 for the reverse
arc, and zero otherwise.
[Section 1, skew adjacency](https://arxiv.org/html/2612.14991v1#S1.p4.1)

The transition matrix is U(t) = exp(tA). Equation (1.2) uses the source
basis column eᵤ and target eᵥ, so the transfer entry is U(t) at row v,
column u. Equation (1.3) and the following display give phase ±1 for
the real skew walk. Multiple state transfer requires perfect state
transfer between every pair of distinct vertices in one set.
[Equations (1.2)–(1.3)](https://arxiv.org/html/2612.14991v1#S1.E2) ·
[MST definition](https://arxiv.org/html/2612.14991v1#S1.p5.1)

Section 2 defines column translation by T_z e_x = e_(x+z). Equation (2.2)
writes the generator as the sum of T_(-s) − T_s over the connections s.
Proposition 2.1 uses the same translation convention in (2.8).
[Translation](https://arxiv.org/html/2612.14991v1#S2.Ex7) ·
[Equation (2.2)](https://arxiv.org/html/2612.14991v1#S2.E2) ·
[Equation (2.8)](https://arxiv.org/html/2612.14991v1#S2.E8)

## Verified locator

ArXiv:2612.14991v1 (9 December 2026), §7(ii), “Transfer subsets of
larger size.”

> A natural question that arises is whether oriented Cayley graphs over non-abelian groups can admit MST on a transfer set of size greater than 4.

[Published question](https://arxiv.org/html/2612.14991v1#S7.I1.ix2.p1.1) · [ArXiv v1](https://arxiv.org/abs/2612.14991v1) · [DOI 10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991)

## Bounded literature check

The preregistration records an arXiv and all-state GitHub search by the
source identifier, title and related multiple-state-transfer terms. It
found no prior resolution of §7(ii) in that scope. Chan, Pantangi,
Razafimahatratra and Sin, arXiv:2510.09873v2, Theorem 4.1, bound transfer
sets by four for normal oriented Cayley graphs on finite solvable groups
admitting perfect state transfer. Their normality hypothesis requires a
conjugacy-closed connection set.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/42644) ·
[Related theorem](https://arxiv.org/html/2510.09873v2#S4.Thmtheorem1)
