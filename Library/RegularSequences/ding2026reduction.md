---
bibkey: ding2026reduction
authors: Yubo Ding
year: 2026
title: "Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences"
doi: null
url: https://arxiv.org/abs/2612.17056v2
claim: "Equation (10.1) defines the original indicator sequence a_m. Theorem 7 gives its rational 2-kernel rank as 2ψ(m) and constructs a digit representation. Question 5 asks for minimal 2-Mahler equations and transcendence and algebraic independence results."
strata_touched:
  - D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder
license: citation-only
triage: anchor
---

# Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences

## Verified locator

For integer modulus $m\ge2$, Section 10 sets $a_m(0)=0$, $a_m(1)=1$,
and gives $a_m(2n)=a_m(n)$ and
$a_m(2n+1)=a_m(n)+a_m(n+\mathbf 1_{m\nmid a_m(n)})$ for $n\ge1$.
Theorem 7 gives rank $2\psi(m)$ and uses an initial coordinate, two
coordinates for each active residue class, and one absorbing coordinate.
At $m=2$ the active classes are $[1:0]$ and $[1:1]$, giving six
coordinates in total.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Theorem 7](https://arxiv.org/html/2612.17056v2#S10.E6)

Section 13, Question 5 asks for the minimal 2-Mahler equations of
the generating functions of $a_m$, $b_2$, and $s_{\mathrm{TM}}$, their
transcendence over $\mathbb Q(x)$, and their algebraic independence
relative to the Stern generating function.
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## Formalization

The original indicator at modulus two has least homogeneous order
six. The proof checks the six digit coordinates against the original
recurrence and uses polynomial independence of the first six
dilations for the lower bound. Signed observation minors give an
attaining operator.
[Modulus-two dossier](../../Problems/ding-2026-original-indicator-mahler-order-modulus-two.md)
