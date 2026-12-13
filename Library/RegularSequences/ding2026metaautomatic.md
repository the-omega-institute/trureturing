---
bibkey: ding2026metaautomatic
authors: Yubo Ding
year: 2026
title: "Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences"
doi: null
url: https://arxiv.org/abs/2612.17056v1
claim: "Definition 1 defines the full k-kernel and its rank over the rationals. Section 13, Question 4 asks for the quadratic rank law for the dual indicator sequence at every modulus 2^r with r at least one."
strata_touched:
  - D5/S1/Recurrence/DingDualIndicator/ResidueModel
  - D5/S1/Recurrence/DingDualIndicator/SuffixOutput
  - D5/S1/Recurrence/DingDualIndicator/KernelRank
license: citation-only
triage: anchor
---

# Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences

## Verified locator

Yubo Ding’s arXiv v1 preprint is dated 10 December 2026. Definition 1,
equation (2.1), and item 2 on page 4 specify the full kernel

$$
K_k(a)=\{(a(k^e n+j))_{n\ge0}: e\ge0,\ 0\le j<k^e\}
$$

and define the rank of an integer sequence as the dimension over
$\mathbb Q$ of its span. At finite dimension this is also the least
dimension of a linear representation of the stated kind.

Section 13, Question 4 on page 42 specifies $b_m(0)=0$, $b_m(1)=1$,
$b_m(2n)=b_m(n)$, and
$b_m(2n+1)=b_m(n)+b_m(n+\mathbf 1_{m\mid b_m(n)})$.
The divisibility condition adds one to the half-index when it holds.
Ding gives ranks $7$, $13$ and $21$ at $m=2$, $4$ and $8$ and asks whether
$\operatorname{rank}_2(b_{2^r})=r^2+3r+3$ for every $r\ge1$.
Equation (10.1) defines a different family $a_m$, whose indicator
uses nondivisibility.

[Versioned preprint](https://arxiv.org/abs/2612.17056v1) · [Definition 1](https://arxiv.org/html/2612.17056v1#S2) · [Question 4](https://arxiv.org/html/2612.17056v1#S13.I1.i4.p1.1)

## Formalization

The present note cites the definition, recurrence and question. The proof
of the all-exponent law uses the lifted direct sum of rational residue
blocks and the common kernel of all suffix observations. Completeness of
the literature screen and global priority are unverified.
