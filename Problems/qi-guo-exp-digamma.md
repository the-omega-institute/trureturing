---
slug: qi-guo-exp-digamma
bibkey: qiguo2009expdigamma
doi: 10.48550/arXiv.0902.2524
url: https://arxiv.org/abs/0902.2524v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/ExpRatioCM/Defs.CompletelyMonotoneOn
---

# Qi–Guo Remark 5 on the full domain of the exponential digamma defect

## Problem

Feng Qi and Bai-Ni Guo write in Remark 5, “It is conjectured that the function \(Q(x)\) defined in (6) is completely monotonic on \((-1,\infty)\), that is, \((-1)^k[Q(x)]^{(k)}\geq 0\) on \((-1,\infty)\) for \(k\geq0\).” In (6), \(Q(x)=\exp(\psi(x+1))-x\), where \(\psi\) is the logarithmic derivative of Gamma. The displayed signs quantify over every real \(x>-1\) and every natural \(k\), beginning with zero. [Qi–Guo arXiv v1, Remark 5](https://arxiv.org/html/0902.2524v1#Thmrem5)

## Motivation

Qi–Guo Theorem 2 gives strict decrease and strict convexity on \((-1,\infty)\). Remark 5 asks for the signs across all orders on that same domain. Qi–Mortici §1.1 asks for complete monotonicity on \((0,\infty)\). [Qi–Guo Theorem 2](https://arxiv.org/html/0902.2524v1#Thmthm2) · [Qi–Mortici dossier](qi-mortici-exp-digamma.md)

## Gap

The low-order results leave the higher-order signs undetermined. The bounded literature search examined those results and related functions, including rational corrections to the exponential digamma function. It found no published settlement of Remark 5 in the examined material. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/40335)

## Route

The full-domain signs restrict to the signs at positive \(x\). Arbitrarily late failures at each point follow from the flat extension of \(\exp(\psi(s))\) across \(s=0\) and the Taylor expansion inside the disk centered at \(s=x+1\) of radius \(x+1\). Taylor expansion at an odd order above the threshold of a hypothetical nonnegative tail propagates nonpositivity toward the flat endpoint, contrary to positivity. [Proof and domain details](qi-mortici-exp-digamma.md#route)

## Falsifier

At \(x=1\), which belongs to both intervals, some signed derivative is negative. The same conclusion holds after any starting order \(N\) at each \(x>-1\). It also refutes complete monotonicity expressed as infinite differentiability together with the full-domain signs.

## Evidence

The frozen Lean result `D5/S3/Analytic/QiGuoExpDigamma/Refutation.result` has the positive-domain `claim` as its literal operand. For the signs-only wording of Remark 5, assuming the signs on the full domain includes the sign contradicted at \(x=1\). The smooth formulation also implies those signs. Holomorphy of the complex exponential of the digamma function gives real analyticity at every \(x>-1\), so smoothness itself holds. [Blueprint](../Blueprint/D5/S3/Analytic/QiGuoExpDigamma/Refutation.md)

## Triage

The full-domain witness is pointwise with arbitrary starting order. The order may depend on both \(x\) and \(N\). A positive third derivative occurs arbitrarily close to \(-1\) from the right, while the paper's strict decrease and strict convexity still hold. [Qi–Guo Theorem 2](https://arxiv.org/html/0902.2524v1#Thmthm2)

## ASSUMED-UNVERIFIED

The quoted wording is Remark 5 of arXiv v1. The wording of the related 2014 journal Remark 3.6 and priority beyond the bounded search remain unverified. [Guo–Qi journal DOI](https://doi.org/10.1515/anly-2014-0001) · [Literature scope](https://github.com/the-omega-institute/trureturing/issues/40335)
