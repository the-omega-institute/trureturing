---
slug: dencil-2026-odd-degree-endpoint-minimum
bibkey: dencil2026boundarymodulus
doi: 10.48550/arXiv.2612.04540
url: https://arxiv.org/abs/2612.04540v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23
  - D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_61
---

# Dencil's odd-degree endpoint minimum

## Problem

J. A. D. Miuran Dencil, *Boundary modulus monotonicity and sharp parameter
classification for terminating hypergeometric polynomials*, arXiv:2612.04540v1,
§24, p. 42, Conjecture 24.1 (Odd-degree endpoint minimum):

> For every odd integer $n\geq 3$ and $1<\alpha\leq 2$,
> $Q_{\alpha,n}(x)\geq Q_{\alpha,n}(-1)\qquad(-1\leq x\leq 1)$.

[Versioned text](https://arxiv.org/html/2612.04540v1#S24.Thmtheorem1).

## Motivation

For odd degrees, the conjecture identifies the minimum of the sign polynomial
on the whole comparison interval for each parameter in $(1,2]$. The paper's
Theorem 23.1 identifies the threshold by its endpoint equation and proves
strict positivity away from the endpoint at the threshold.
[Theorem 23.1](https://arxiv.org/html/2612.04540v1#S23.Thmtheorem1)

## Gap

The definitions in `D5.S3.Analytic.Polynomial.DencilEndpointMinimum` are used
throughout.

| Source object | Lean declaration | Correspondence |
| --- | --- | --- |
| Coefficient $c_j$ | `coeff` | The finite Pochhammer ratio of the terminating hypergeometric polynomial. |
| Correlation $d_k$ | `beta` | Negative of $d_k$, with indices $1\leq j\leq n-k$. |
| Sign polynomial $Q_{\alpha,n}$ | `Q` | The sum $-\sum_{k=1}^{n-1} k d_k U_{k-1}$. |
| Conjecture 24.1 | `conjecture` | All odd $n\geq3$, $1<\alpha\leq2$, $-1\leq x\leq1$. |

## Route

The theorem is
`D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1`
with the quantifiers and inequality of `conjecture` written out in its type.

The existing theorem `odd_endpoint_minimum_le_23` covers odd degrees through
23. For odd degrees at least 61 the first conjunct of
`endpoint_minimum_of_odd_degree_ge_61` gives the weak inequality by
nonnegativity of the endpoint difference. The smooth estimates split at
$t=17/20$ for $t=\alpha-1$ and retain the linear and quadratic
parameter factors of the error. For $t\geq17/20$, the reflected secant
has the stronger constant $179/2000$. Cauchy estimates on radius-$3/4$
circles control the removable oscillatory term. The short arcs split at
$(n+t)u=2,4$, with $x=-\cos u$, and the middle-arc gain exceeds $6/100$.
The Abel comparison covers $3/4\leq x\leq1$.

The remaining degrees are the 18 odd numbers 25 through 59. For each such
degree, `checkEndpointMinimum n 8` certifies all $2n-1$ parameter rows.
Degree 25 uses 49 rows, and degrees 27 through 59 use 1,445 rows. The 1,494 rows use integer Bernstein coefficients and dyadic subdivision.
The packed signed coefficient identities preserve the original dense
convolutions, and the shared Bernstein transform preserves the original row
test. All row batches are contiguous and cover the complete index range.
The theorem `endpoint_minimum_of_check` converts each successful degree
check into the real interval comparison. Oddness gives exhaustiveness.

## Falsifier

An odd degree $n\geq 3$, a parameter $1<\alpha\leq 2$, and a point
$-1\leq x\leq 1$ with $Q_{\alpha,n}(x)<Q_{\alpha,n}(-1)$ would contradict
the theorem.

## Evidence

The Lean kernel checked `dencil_conjecture_24_1` on its full domain. The
exact-statement check matched `conjecture`, and the theorem's axiom closure
is `propext`, `Classical.choice`, and `Quot.sound`. The residual proof checks
all 1,494 rows across the 18 degrees.
[Preregistration #40422](https://github.com/the-omega-institute/trureturing/issues/40422)

## Triage

Conjecture 24.1 is a tier-one theorem target from §24 of the versioned source.

### What the settlement shows

**Proved.** The finite certificates and the two boundary theorems cover every
odd degree in the source statement, including $\alpha=2$ and both endpoints
of the comparison interval. For each degree and parameter in that statement,
the sign polynomial is nonnegative throughout $[-1,1]$ exactly when its value
at $-1$ is nonnegative. One direction evaluates at $-1$, and the other
transports the endpoint sign through the inequality. Theorem 23.1 supplies
the separate threshold and derivative conclusions at its root.

## ASSUMED-UNVERIFIED

The preregistration and subsequent repository and GitHub searches found no prior
full settlement in the searched material. Forward citation coverage is
unverified. See the source note
`D5/L/Analysis/dencil2026boundarymodulus`.
