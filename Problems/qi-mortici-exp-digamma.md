---
slug: qi-mortici-exp-digamma
bibkey: qimortici2015expdigamma
doi: 10.48550/arXiv.1503.03020
url: https://arxiv.org/abs/1503.03020v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/ExpRatioCM/Defs.CompletelyMonotoneOn
---

# Qi–Mortici §1.1 on complete monotonicity of the exponential digamma defect

## Problem

Feng Qi and Cristinel Mortici write in §1.1, p. 2, “By the way, as a conjecture posed in [15, Remark 3.6], the complete monotonicity of the function \(Q(x)\) on \((0,\infty)\) still keeps open.” Here \(Q(x)=\exp(\psi(x+1))-x\) and \(\psi(s)=\Gamma'(s)/\Gamma(s)\) for \(s>0\). Their definition immediately following the question requires infinite differentiability and \((-1)^kQ^{(k)}(x)\ge0\) for every \(x>0\) and every natural \(k\), including \(k=0\). Their reference [15] is the Guo–Qi journal article. [Qi–Mortici arXiv v1, p. 2](https://arxiv.org/pdf/1503.03020v1#page=2) · [Guo–Qi journal DOI](https://doi.org/10.1515/anly-2014-0001)

## Motivation

Complete monotonicity would extend the known low-order sign pattern to every order on the positive half-line. The separate Qi–Guo Remark 5 imposes the signs on the larger domain \((-1,\infty)\). [Qi–Guo dossier](qi-guo-exp-digamma.md)

## Gap

Strict decrease and strict convexity of \(Q\) were established through the gamma-ratio family of Elezović, Giordano and Pečarić and also appear in Qi–Guo Theorem 2. The bounded survey discussed in the preregistration found adjacent results on rational corrections and other digamma functions. The adjacent results concern low orders, rationally corrected exponentials (Sun et al.), different digamma expressions (Matejíčka), or logarithmic complete monotonicity of a digamma power (Krasniqi). Qi–Agarwal surveys related Gamma and digamma inequalities. The bounded screen found no settlement of this all-orders claim. [Elezović–Giordano–Pečarić](https://doi.org/10.7153/mia-03-26) · [Qi–Guo Theorem 2](https://arxiv.org/html/0902.2524v1#Thmthm2) · [Qi–Agarwal](https://doi.org/10.1186/s13660-019-1976-z) · [Sun et al.](https://doi.org/10.1186/s13660-016-1084-2) · [Matejíčka](https://doi.org/10.1186/s13660-018-1936-z) · [Krasniqi](https://arxiv.org/abs/2609.33959) · [Literature scope](https://github.com/the-omega-institute/trureturing/issues/40335)

## Route

For \(s=x+1>0\), put \(F(s)=\exp(\psi(s))\). The digamma recurrence gives \(F(s)=\exp(-1/s)\exp(\psi(s+1))\). The zero extension is smooth and has every derivative zero at \(s=0\). If \(F^{(k)}\le0\) throughout \((0,b)\), repeated use of the mean value theorem from zero gives \(F\le0\) there, contradicting positivity.

Fix \(s_0=x+1>0\) and \(N\in\mathbb N\). Choose the odd \(k=2N+3\). The complex version of \(F\) is holomorphic on the right half-plane. For \(0<s<s_0\) the Taylor expansion of \((-1)^k F^{(k)}(s)\) about \(s_0\) has \(n\)-th term \((s_0-s)^n(-1)^{k+n}F^{(k+n)}(s_0)/n!\). The affine term in \(Q\) has zero derivative at every order \(k+n\). If all signed derivatives of \(Q\) at \(x\) from order \(N\) onward were nonnegative, every term would be nonnegative, yielding \(F^{(k)}\le0\) throughout \((0,s_0)\). [Digamma recurrence](https://dlmf.nist.gov/5.5.E2)

## Falsifier

For every \(x>-1\) and every \(N\in\mathbb N\), some \(k\ge N\) satisfies \((-1)^kQ^{(k)}(x)<0\). In particular \(x=1\) refutes the sign condition on \((0,\infty)\).

## Evidence

The result is `D5/S3/Analytic/QiGuoExpDigamma/Refutation.result`, a closed theorem of type `Not claim` with statement ID `sha256:318c7f7189b36944c46776bd370e9bc6c5220adf133c7ce2576377c22079f503`. The frozen predicate in `claim` has analytic rank \(\omega\), written \(\top\) in Lean, and the same signed inequalities. For this specific \(Q\), analyticity on \((-1,\infty)\) follows from the complex Gamma logarithmic derivative, restriction to the real axis and subtraction of \(x\). Thus both smoothness clauses hold on \((0,\infty)\), and the predicate is equivalent there to the authors' formulation with rank \(\infty\). [Blueprint](../Blueprint/D5/S3/Analytic/QiGuoExpDigamma/Refutation.md)

## Triage

The proof establishes arbitrarily late violations at each point and gives a positive third derivative in every right neighborhood of \(-1\). The known first- and second-order signs are compatible with these results. The argument makes no assertion about the first failing order as a function of \(x\) or about uniform bounds for that order. [Qi–Guo Theorem 2](https://arxiv.org/html/0902.2524v1#Thmthm2)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded screen and the wording of the 2014 journal Remark 3.6 remain unverified. The quoted statement is from the indicated Qi–Mortici preprint. [Registration and literature scope](https://github.com/the-omega-institute/trureturing/issues/40335)
