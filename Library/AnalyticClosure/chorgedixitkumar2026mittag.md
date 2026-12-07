---
bibkey: chorgedixitkumar2026mittag
authors: "Shashank Chorge, Atul Dixit, and Gaurav Kumar"
year: 2026
title: "An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)"
doi: null
url: "https://arxiv.org/abs/2612.05967v1"
claim: "Section 10(2) asks for the order in the second parameter b of the entire function E_{2,b}(z) for fixed z."
strata_touched:
  - D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth
  - D5/S3/Analytic/Fourier/ChorgeCosineRefutation
license: citation-only
triage: anchor
---
<!-- GID: D5/L/AnalyticClosure/chorgedixitkumar2026mittag -->
# Order in the second Mittag-Leffler parameter

## Verified locator

- https://arxiv.org/abs/2612.05967v1
- Equation (1.21) and Theorem 1.5 on p. 6 and §10(2) on p. 34 of v1.

## Source question

> For a fixed \(z\), now that the Taylor coefficients \(a_n(z)\) of the entire function \(E_{2,b}(z)\) in variable \(b\) are explicitly known (see (1.22)), it would be nice to find its order.

Equation (1.21) specializes to the series \(\sum_{n\ge0}z^n/\Gamma(2n+b)\). The paper states entire dependence on \(b\) for every fixed complex \(z\), citing Rogosin, Giraldi and Mainardi, Proposition 2.2. Theorem 1.5 gives the explicit expansion about \(b=1\) for positive real \(z\). The next sentence of §10(2) concerns the known order when \(z\) varies with the two parameters fixed. [Rogosin, Giraldi and Mainardi](https://arxiv.org/abs/2408.05225v2)

## Cosine integral and differentiation

Corollary 5.3, p. 18, states (5.8) for natural \(k\) and positive real
\(w\). Its final addend is
\( (-2)^{k-2}(\log^k(-iw)-\log^k(iw))/(iw) \). Section 10(1), p. 34,
asks for a direct proof and proposes the right-half-plane extension.
The proof of the corollary cites the cosine-series identity (5.10),
which restates Dixit–Rahul Kumar Theorem 1.7.
[Equation (5.8)](https://arxiv.org/html/2612.05967v1#S5.E8)
[Section 10(1)](https://arxiv.org/html/2612.05967v1#S10.I1.i1.p1.1)
[Antecedent Theorem 1.7](https://arxiv.org/pdf/2209.12658v4)
