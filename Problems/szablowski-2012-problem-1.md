---
slug: szablowski-2012-problem-1
bibkey: szablowski2012peculiar
doi: 10.1088/1751-8113/45/36/365207
url: https://arxiv.org/pdf/1204.0972v2#page=8
triage: theorem
motivation_gids:
  - D5/S3/Analysis/SzablowskiProblem1Refutation.result
---

# Szabłowski’s Problem 1 on the Askey–Wilson generating series

## Problem

Section 3, p. 8 asks whether
\[
D_{q,t}^{,n}F(x,t)=GAW_n(x\mid a,b,c,d,t,q)F(x,t),\qquad
F(x,t)=\sum_{i\ge0}\frac{t^i}{(q;q)_i}AW_i(x\mid a,b,c,d,q),
\]
where the family indexed by \(n\ge-1\) consists of “orthogonal (i.e. satisfying some 3-term recurrence) polynomials in x.” The two occurrences of \(F\) use the same normalization (1.6). [Problem 1, author v2](https://arxiv.org/pdf/1204.0972v2#page=8)

The formal claim uses the full real \(x\) interval \([-1,1]\), every derivative order \(n\ge0\), and \(|t|<1\). It quantifies over all real \(a,b,c,d\) with the coefficient denominators of (1.6) defined, for \(-1<q<1\). The unscaled series has vanishing denominators at \(q=1\). Remark 4 uses separate classical formulas there. The identity uses the summable series on the finite orbit needed at each order, with the power-series value at zero coming from (3.1). The recurrence has arbitrary real coefficients with nonzero leading and backward coefficients at the three-term steps, and an initial member for index \(-1\). [Definitions and conventions](https://arxiv.org/pdf/1204.0972v2#page=3) · [Remarks 3–4](https://arxiv.org/pdf/1204.0972v2#page=6)

## Motivation

Theorem 1 and Conjecture 1 relate Jackson derivatives of generating functions lower in the Askey–Wilson scheme to polynomials in the next family. Problem 1 asks whether this construction continues beyond the Askey–Wilson family. [§§2–3](https://arxiv.org/pdf/1204.0972v2#page=5)

## Gap

The order-one identity already fails at \(q=0\), \(a=b=t=1/2\), \(c=d=-1/2\), with all connection denominators nonzero. These parameters also lie in the strict unit box. Any proposed family would give a single real polynomial at order one, so the obstruction applies before using its recurrence. [Issue #44056](https://github.com/the-omega-institute/trureturing/issues/44056)

## Route

The recurrence uses the coefficient \(d_n\) as printed in (1.5) away from \((n,q)=(0,0)\). At \(n=0\) and \(q\ne0\), the factor \(q^{-1}(1-1-q)\) equals \(-1\), so \(d_0=a+b+c-abc\). The unique punctured limit fills the value at \(q=0\) and gives \(d_0=-5/8\) for the continuous dual Hahn parameters \((b,c,d)=(1/2,-1/2,-1/2)\).

At the witness, the connection formula (1.6) has the degree-one correction \(-5/8\) and gives
\[
A_0=1,\quad A_1=2x,\quad A_2=4x^2-25/16,\quad A_3=8x^3-5x,
\]
with \(A_{n+1}=2xA_n-A_{n-1}\) for \(n\ge3\). For \(|x|\le1/4\), the absolute values of the terms \(2^{-n}A_n(x)\) are at most \((3/4)^n\). Summing the shifted recurrence gives
\[
64(5/4-x)F(x,1/2)=x+55,
\qquad F(x,0)=1.
\]
The first Jackson quotient on the left of the proposed identity is \(2(F(x,1/2)-F(x,0))\). Clearing the denominator gives \((x+55)P(x)=130x-50\) on the test interval.

## Falsifier

The polynomial \((X+55)P-130X+50\) would vanish on the test interval, hence identically. Its value at \(-55\) is \(7200\). Evaluation at \(-55\) is applied only to the cleared polynomial.

## Evidence

The designated Lean theorem has literal type `¬ claim`. The source proves the fixed-parameter specialization of the continuous dual Hahn recurrence and of the finite connection formula, including the degree-one exception, and proves convergence at both series arguments on the test interval. The full \([-1,1]\) identity would in particular hold on that interval. [Lean owner](../D5/S3/Analysis/SzablowskiProblem1Refutation.lean) · [Library note](../Library/Analysis/szablowski2012peculiar.md)

## Triage

Tier 1 named problem. The counterexample applies to the identity in Problem 1 as displayed in the author’s v2, including its real interior parameter regime. [Bibliographic DOI](https://doi.org/10.1088/1751-8113/45/36/365207) · [Issue #44056](https://github.com/the-omega-institute/trureturing/issues/44056)

## ASSUMED-UNVERIFIED

Publication priority beyond the literature recorded in the preregistration remains unverified. The equation text is taken from the author’s v2. [Issue #44056](https://github.com/the-omega-institute/trureturing/issues/44056)
