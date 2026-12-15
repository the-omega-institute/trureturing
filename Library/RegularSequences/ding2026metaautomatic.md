---
bibkey: ding2026metaautomatic
authors: Yubo Ding
year: 2026
title: "Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences"
doi: null
url: https://arxiv.org/abs/2612.17056v1
claim: "Definition 1 defines the full k-kernel and its rational rank. Section 13, Question 4 asks for the quadratic rank law at every modulus 2^r with r at least one. Question 5 asks for minimal 2-Mahler equations, transcendence and algebraic independence relative to the Stern generating function."
strata_touched:
  - D5/S1/Recurrence/DingDualIndicator/ResidueModel
  - D5/S1/Recurrence/DingDualIndicator/SuffixOutput
  - D5/S1/Recurrence/DingDualIndicator/KernelRank
  - D5/S1/Recurrence/DingDualIndicator/MahlerOrder
  - D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder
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

The v2 preprint, *Reduction and Complexity of Meta-Automatic and
Meta-Regular Sequences*, asks in Section 13, Question 5 for minimal
2-Mahler functional equations for the generating functions of $a_m$, $b_2$
and $s_{\mathrm{TM}}$, for their transcendence over $\mathbb Q(x)$, and for
their algebraic independence relative to the Stern generating function.
[Versioned v2 preprint](https://arxiv.org/abs/2612.17056v2) · [Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## Formalization

The proof of the all-exponent rank law uses the lifted direct sum of
rational residue blocks and the common kernel of all suffix observations.
The $b_2$ generating series has least homogeneous 2-Mahler order five,
with an operator given by signed maximal minors. For the original indicator
at modulus two, the recurrence (10.1) and the six digit coordinates in
the proof of Theorem 7 give the homogeneous system used to prove least
order six. The polynomial independence of the first six dilations
supplies the lower bound. The other original-indicator moduli, the
$s_{\mathrm{TM}}$ equation, and the transcendence and independence
clauses are outside the scope of these formalizations. Completeness of
the literature screen and global priority are unverified.
[Question 4 dossier](../../Problems/ding-2026-dual-indicator-kernel-rank.md) · [Question 5 dossier](../../Problems/ding-2026-dual-indicator-mahler-order-modulus-two.md)

[Original modulus-two dossier](../../Problems/ding-2026-original-indicator-mahler-order-modulus-two.md) · [Recurrence (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Theorem 7](https://arxiv.org/html/2612.17056v2#S10.E6)
