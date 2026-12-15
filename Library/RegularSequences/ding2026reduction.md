---
bibkey: ding2026reduction
authors: Yubo Ding
year: 2026
title: "Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences"
doi: null
url: https://arxiv.org/abs/2612.17056v2
claim: "Equation (11.3) defines the Thue–Morse-coupled Stern sequence. Proposition 13 gives its five digit coordinates and their transition matrices. Question 5 asks for minimal 2-Mahler equations and transcendence and algebraic independence results."
strata_touched:
  - D5/S1/Recurrence/DingThueMorse/MahlerOrder
license: citation-only
triage: anchor
---

# Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences

## Verified locator

Section 11 sets $s_{\mathrm{TM}}(0)=0$, $s_{\mathrm{TM}}(1)=1$, and gives
$s_{\mathrm{TM}}(2n)=s_{\mathrm{TM}}(n)$ and
$s_{\mathrm{TM}}(2n+1)=s_{\mathrm{TM}}(n)+2s_{\mathrm{TM}}(n+(s_{\mathrm{TM}}(n)\bmod 2))+1$
for $n\ge1$. Proposition 13 in Section 11.3 gives the five digit
coordinates at indices $n,2n+1,4n+1,4n+3,8n+5$ and their transition
matrices in equation (11.10).
[Versioned preprint](https://arxiv.org/abs/2612.17056v2) · [Equation (11.3)](https://arxiv.org/html/2612.17056v2#S11.E3) · [Proposition 13](https://arxiv.org/html/2612.17056v2#Thmproposition13) · [Equation (11.10)](https://arxiv.org/html/2612.17056v2#S11.E10)

Section 13, Question 5 asks for the minimal 2-Mahler equations of
the generating functions of $a_m$, $b_2$, and $s_{\mathrm{TM}}$, their
transcendence over $\mathbb Q(x)$, and their algebraic independence
relative to the Stern generating function.
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## Formalization

The generating series of $s_{\mathrm{TM}}$ has least homogeneous
2-Mahler order four. The repository proof uses linear independence
over $\mathbb Q[x]$ of the first four dilations and constructs an
attaining operator from signed observation minors.
[Thue–Morse dossier](../../Problems/ding-2026-thue-morse-mahler-order.md)
