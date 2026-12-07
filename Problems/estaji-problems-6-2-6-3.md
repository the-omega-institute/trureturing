---
slug: estaji-problems-6-2-6-3
bibkey: estaji2026nabsorbingideals
doi: null
url: https://arxiv.org/html/2611.26977v1#S6
triage: theorem
motivation_gids:
  - D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff
---

## Problem

Estaji's Problems 6.2 and 6.3 ask for one zero-set criterion for \(I_z=Q\), where \(Q\) is a \(z\)-ideal of \(C(X,\mathbb R)\) and \(I=Q\cap\bigcap_{i\in\mathrm{Fin}(k)}(f_i)\). Here \((f_i)\) is the singleton span and \(h\in I_z\) means that some \(g\in I\) satisfies \(Z(g)\subseteq Z(h)\). Problem 6.2 specifies \(Q\) as an \(n\)-absorbing \(z\)-ideal given as a prime intersection. Problem 6.3 requests the criterion without first-countability. [arXiv:2611.26977v1, §6](https://arxiv.org/html/2611.26977v1#S6)

## Motivation

A principal factor forces every member of the intersection to vanish on its generator's zero set. The equality asks exactly when these factors impose no additional vanishing on \(Q\) after taking the \(z\)-closure.

## Gap

Theorem 5.3 gives common-zero-set preservation under \(z\)-closure in the absorbing-ideal setting. The questions require an exact comparison with the given \(Q\) for arbitrary finite principal factors. The comparison includes generators that vanish and the empty family.

## Route

Set \(K(Q)=\bigcap_{h\in Q}Z(h)\). If a closure witness \(g\in I\) has \(Z(g)\subseteq Z(h)\), then \(h\in Q\) by the \(z\)-ideal property. Divisibility of \(g\) by \(f_i\) gives \(Z(f_i)\subseteq Z(g)\subseteq Z(h)\). Conversely, if these vanishing requirements hold for \(h\in Q\), then \(h\prod_i f_i\) belongs to \(I\) and has zero set exactly \(Z(h)\). The equality follows precisely when every \(h\in Q\) meets the vanishing requirements, or equivalently \(\bigcup_i Z(f_i)\subseteq K(Q)\).

## Falsifier

A point \(x\in Z(f_i)\setminus K(Q)\) gives an \(h\in Q\) with \(h(x)\ne0\). Each possible witness \(g\in I\) vanishes at \(x\), so \(h\) cannot be in \(I_z\). If the inclusion holds, the product construction supplies a witness for every \(h\in Q\).

## Evidence

The exact source bridge uses the same singleton spans, finite index set, and witness-based closure. Taking the given prime intersection for \(Q\) specializes the statement to Problem 6.2. The arbitrary topology specializes to Problem 6.3 with no first-countability requirement. Both passages are recorded by the same result. [Established proof and independent reproduction](https://github.com/the-omega-institute/trureturing/issues/36544#issuecomment-7287899720)

## Triage

### What the settlement shows

The criterion is proved by `D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff`. The product identity uses only finite multiplication of continuous real-valued maps and the zero-product property of the reals. The equivalence applies to arbitrary topological spaces and all \(z\)-ideals, including the whole ring. At \(k=0\) the union is empty and equality always holds. A unit generator contributes an empty zero set, and a zero generator makes equality equivalent to \(Q=(0)\). The same conclusion answers both questions in §6. Problem 6.1 asks for the existence of an intersection representation and has its own endpoint.

## ASSUMED-UNVERIFIED

Publication priority is outside the mathematical conclusion. The literature scope documented in the owning issue leaves the cited Part II preprint and Mason's full 1973 paper unchecked. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/36544)
