---
slug: xu-ji-qiu-2026-fuzzy-metric-problem-3
bibkey: xujiqiu2026fuzzycontractions
doi: null
url: https://arxiv.org/abs/2609.03372v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2
---

# A non-Cauchy strict fuzzy contraction for product and Łukasiewicz

## Problem

Fengshuo Xu, Haitao Ji and Dong Qiu, *On fuzzy contractions in fuzzy metric
spaces*, arXiv:2609.03372v1, §4, p. 8, Problem 3 asks the following.

> Does there exist a strictly fuzzy ψ-contractive sequence that is not Cauchy in a GV-fuzzy metric space equipped with the product t-norm or the Łukasiewicz t-norm? In other words, does the choice of the continuous t-norm affect the validity of the statement that strictly fuzzy ψ-contractive implies Cauchy?

[Problem 3](https://arxiv.org/html/2609.03372v1#S4.p5.1)

## Motivation

The authors' natural-number counterexample uses the minimum t-norm.
The question asks whether product or Łukasiewicz permits the same failure
of the universal implication over GV spaces.

## Route

Use the authors' similarity on the natural numbers, defined by
$M(i,j,t)=1/(1+q_t(i,j))$ where $q_t$ is zero on the diagonal and
$2^{\mu_t(i,j)-t}$ off it, with
$\mu_t(i,j)=|i-j|/(2^t-1)-\min(i,j)$ in real arithmetic.
The minimum triangle implies the triangle for every continuous t-norm,
since monotonicity and neutrality of one bound the operation by minimum.
The identity sequence satisfies the shift equation with the authors'
control $\psi(u)=2u/(1+u)$. For each proposed tail $N$ use indices $N$
and $2N+1$ at time one, where the similarity equals one half.

## Falsifier

Failure of the minimum triangle at any positive real input times,
failure of the shift equation at any index pair or positive time, or
failure of the claimed time-one witness on any tail would refute this route.

## Evidence

`problem3` gives the GV certificate for an arbitrary continuous t-norm,
strict fuzzy contractivity and the shift equality at all pairs and positive
real times, the explicit value on every tail and failure of the Cauchy
condition. Substituting the bundled product and Łukasiewicz norms gives
the named instances.

The model and sequence are due to Xu, Ji and Qiu.
[Definition 3.1](https://arxiv.org/html/2609.03372v1#S3.Thmtheorem1)
[Theorem 3.2](https://arxiv.org/html/2609.03372v1#S3.Thmtheorem2)
[Theorem 3.6](https://arxiv.org/html/2609.03372v1#S3.Thmtheorem6)
The tier-one target was preregistered in [issue #45540](https://github.com/the-omega-institute/trureturing/issues/45540).

## Gap

The result covers all continuous t-norms in the existential question.
It concerns the universal implication over spaces admitting the chosen norm.

## Triage

The primary text poses Problem 3 separately from its minimum-t-norm
example. The transfer is a consequence of the paper's example and
pointwise t-norm comparison. The preregistration records searches that
located related property NC and fixed-point results.
[Property NC](https://arxiv.org/html/2104.09155v1#S7)
[Fixed-point antecedent](https://arxiv.org/pdf/1410.5748v3)

## ASSUMED-UNVERIFIED

Journal publication and priority beyond the screened public sources
remain unverified.
