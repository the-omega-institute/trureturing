---
bibkey: knipferromanmatchevamatchev2026maximalmagic
authors: Marco Knipfer, Alexander Roman, Katia Matcheva and Konstantin T. Matchev
year: 2026
title: Analytical Landscape of Maximal Magic for Two-Qutrit States and Beyond
doi: null
url: https://arxiv.org/abs/2607.07197v1
claim: Equation (59) conjectures the maximal second stabilizer Rényi entropy for two qudits of prime local dimension.
strata_touched: []
license: citation-only
triage: anchor
---

# Cubic phases and the maximal magic conjecture

Equation (59) predicts that the maximum of the second stabilizer
Rényi entropy for two prime-dimensional qudits is
\(\log(p^4/(2p^2-1))\). Section IV.1 studies the two-ququint case.
[Original Eq. (59)](https://arxiv.org/html/2607.07197v1#S4.E59)

For \(q=p^2\) and \(p\ge5\), the normalized finite-field cubic
phase \(x\mapsto q^{-1/2}\exp(2\pi i\,\operatorname{Tr}_{\mathbb F_q/\mathbb F_p}(kx^3)/p)\) with
\(k\ne0\) attains the conjectured value and is a strict local
maximum on complex projective space. In the raw fourth-moment
objective its second-order coefficient is at least
\[
  \left(4-\frac{20}{q}-\frac{8}{\sqrt q}\right)
    \mathbb E_x |h(x)|^2
\]
for a mean-zero amplitude and phase perturbation \(h\).
The proof Fourier transforms the rectangle correlation and
bounds the resulting two-by-two Hermitian forms by the
classical Kloosterman estimate. For two ququints the displayed
coefficient is \(8/5\).

The global inequality remains open. Any state beating the
conjectured value must have collision probability strictly
between \(1/q\) and \((3q-1)/(q(q+1))\) in every Clifford
translate of the computational basis.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1147)

## A sharp bound on a complex modulation subspace

For every additive line \(H\subset\mathbb F_{p^2}\), take the
complex span of the cubic state's modulations by characters
annihilating \(H\). Every normalized state in this \(p\)-dimensional
subspace satisfies the conjectured upper bound for the second
stabilizer Rényi entropy when \(p\ge5\). Nonuniform probabilities
on \(\mathbb F_{p^2}/H\) give a strict inequality.

In the rectangle Parseval identity, one step in \(H\) cancels
the phases of the arbitrary complex quotient factor. The
orthogonal line for the cubic trace lets the other step
supply a full character sum on the quotient. Depending on
whether the two lines coincide, retaining these rectangles
gives one of two sharp lower bounds for the raw Weyl fourth
moment. The cubic state attains both bounds at uniform
quotient probabilities.
[Proof of the global subspace bound](https://github.com/the-omega-institute/trureturing-requests/issues/1147#issuecomment-7315236039)
