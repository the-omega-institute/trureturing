---
bibkey: ding2026reduction
authors: Yubo Ding
year: 2026
title: "Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences"
doi: null
url: https://arxiv.org/abs/2612.17056v2
claim: "Equation (10.1) defines the original indicator sequence a_m, and Theorem 7 gives its rational 2-kernel rank and digit representation. Equation (11.3) defines the Thue–Morse-coupled Stern sequence, and Proposition 13 gives its five digit coordinates and transition matrices. Question 5 asks for minimal 2-Mahler equations, transcendence, and algebraic independence."
strata_touched:
  - D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder
  - D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder
  - D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder
  - D5/S1/Recurrence/DingThueMorse/MahlerOrder
license: citation-only
triage: anchor
---

# Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences

## Verified locator

[Versioned preprint](https://arxiv.org/abs/2612.17056v2)

### Original indicator sequence

For integer modulus $m\ge2$, Section 10 sets $a_m(0)=0$, $a_m(1)=1$,
and gives $a_m(2n)=a_m(n)$ and
$a_m(2n+1)=a_m(n)+a_m(n+\mathbf 1_{m\nmid a_m(n)})$ for $n\ge1$.
Theorem 7 gives rank $2\psi(m)$ and uses an initial coordinate, two
coordinates for each active residue class, and one absorbing coordinate.
At $m=2$ the active classes are $[1:0]$ and $[1:1]$, giving six
coordinates in total.
[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1) · [Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7) · [Equation (10.6)](https://arxiv.org/html/2612.17056v2#S10.E6)

### Thue–Morse-coupled Stern sequence

Section 11 sets $s_{\mathrm{TM}}(0)=0$, $s_{\mathrm{TM}}(1)=1$, and gives
$s_{\mathrm{TM}}(2n)=s_{\mathrm{TM}}(n)$ and
$s_{\mathrm{TM}}(2n+1)=s_{\mathrm{TM}}(n)+2s_{\mathrm{TM}}(n+(s_{\mathrm{TM}}(n)\bmod 2))+1$
for $n\ge1$. Proposition 13 in Section 11.3 gives the five digit
coordinates at indices $n,2n+1,4n+1,4n+3,8n+5$ and their transition
matrices in equation (11.10).
[Equation (11.3)](https://arxiv.org/html/2612.17056v2#S11.E3) · [Proposition 13](https://arxiv.org/html/2612.17056v2#Thmproposition13) · [Equation (11.10)](https://arxiv.org/html/2612.17056v2#S11.E10)

### Question 5

Section 13, Question 5 asks for the minimal 2-Mahler equations of
the generating functions of $a_m$, $b_2$, and $s_{\mathrm{TM}}$, their
transcendence over $\mathbb Q(x)$, and their algebraic independence
relative to the Stern generating function.
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1)

## Formalization

### Original indicator at modulus two

The generating series of $a_2$ has least homogeneous 2-Mahler order
six. The proof checks the six digit coordinates against the original
recurrence and uses polynomial independence of the first six
dilations for the lower bound. Signed observation minors give an
attaining operator.
Theorem `D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.ding_q5_a_two`.
[Blueprint](../../Blueprint/D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.md#L49) ·
[Modulus-two dossier](../../Problems/ding-2026-original-indicator-mahler-order-modulus-two.md)

### Original indicator at modulus three

The generating series of $a_3$ has least homogeneous 2-Mahler order
eight. The repository proof gives an attaining operator by signed
observation minors and proves polynomial independence of the first
eight dilations.
Theorem `D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder.ding_q5_a_three`.
[Blueprint](../../Blueprint/D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder.md) ·
[Modulus-three dossier](../../Problems/ding-2026-original-indicator-mahler-order-modulus-three.md)

### Thue–Morse-coupled Stern series

The generating series of $s_{\mathrm{TM}}$ has least homogeneous
2-Mahler order four. The repository proof uses linear independence
over $\mathbb Q[x]$ of the first four dilations and constructs an
attaining operator from signed observation minors.
Theorem `D5/S1/Recurrence/DingThueMorse/MahlerOrder.ding_q5_thue_morse`.
[Blueprint](../../Blueprint/D5/S1/Recurrence/DingThueMorse/MahlerOrder.md#L51) ·
[Thue–Morse dossier](../../Problems/ding-2026-thue-morse-mahler-order.md)

### Original indicator at modulus four

Theorem 7 gives twelve rational digit coordinates at modulus four.
The generating series of those coordinates satisfy a polynomial
relation, which leaves eleven coordinates in the reduced system.
The minimal-equation calculation uses this quotient and the
independence of the first eleven dilations over rational polynomials.
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7) ·
[Modulus-four dossier](../../Problems/ding-2026-original-indicator-mahler-order-modulus-four.md)

### Original indicator at modulus five

The original modulus-five series has least homogeneous 2-Mahler order
twelve over rational functions. The twelve coordinate series are
polynomially independent, and the signed maximal minors of the
level-twelve observation matrix give an attaining operator.
[Modulus-five dossier](../../Problems/ding-2026-original-indicator-mahler-order-modulus-five.md)
