---
slug: dencil-2026-odd-degree-endpoint-minimum
bibkey: dencil2026boundarymodulus
doi: 10.48550/arXiv.2612.04540
url: https://arxiv.org/abs/2612.04540v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1
---

# Dencil's odd-degree endpoint minimum

## Problem

J. A. D. Miuran Dencil, *Boundary modulus monotonicity and sharp parameter
classification for terminating hypergeometric polynomials*, arXiv:2612.04540v1,
§24, p. 42, Conjecture 24.1 (Odd-degree endpoint minimum):

> For every odd integer $n\geq 3$ and $1<\alpha\leq 2$,
> $Q_{\alpha,n}(x)\geq Q_{\alpha,n}(-1)\qquad(-1\leq x\leq 1)$.

[Versioned text](https://arxiv.org/html/2612.04540v1#S24.Thmtheorem1).

The issue preregisters the exact statement and tier-one resolution.
[#40422](https://github.com/the-omega-institute/trureturing/issues/40422)

## Formal reading

The definitions in `D5.S3.Analytic.Polynomial.DencilEndpointMinimum` are used
throughout.

| Source object | Lean declaration | Correspondence |
| --- | --- | --- |
| Coefficient $c_j$ | `coeff` | The finite Pochhammer ratio of the terminating hypergeometric polynomial. |
| Correlation $d_k$ | `beta` | Negative of $d_k$, with indices $1\leq j\leq n-k$. |
| Sign polynomial $Q_{\alpha,n}$ | `Q` | The sum $-\sum_{k=1}^{n-1} k d_k U_{k-1}$. |
| Conjecture 24.1 | `conjecture` | All odd $n\geq3$, $1<\alpha\leq2$, $-1\leq x\leq1$. |

## Route

The final theorem is
`D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1`
with its type written out as the proposition `conjecture`.

The existing theorem `odd_endpoint_minimum_le_23` covers odd degrees through
23. For odd degrees at least 77 the first conjunct of
`endpoint_minimum_of_odd_degree_ge_77` gives the weak inequality by
nonnegativity of the endpoint difference.

The remaining degrees are the 26 odd numbers 25 through 75. For each such
degree, `checkEndpointMinimum n 8` certifies all $2n-1$ parameter rows.
The 2,574 rows use integer Bernstein coefficients and dyadic subdivision.
The packed signed coefficient identities preserve the original dense
convolutions, and the shared Bernstein transform preserves the original row
test. All row batches are contiguous and cover the complete index range.
For the largest degrees, four batches share the verified tables. Their
subdivision rule computes the same midpoint rows by reading the two edges
of a shrinking triangle of adjacent sums.
The theorem `endpoint_minimum_of_check` converts each successful degree
check into the real interval comparison. Oddness gives exhaustiveness.

## Literature scope

The versioned paper states the conjecture independently of Theorem 23.1,
whose endpoint comparison is at the degree-dependent threshold. The
preregistration and subsequent repository and GitHub searches found no prior
full settlement in the searched material. Forward citation coverage is
unverified. See the source note
`D5/L/Asymptotics/dencil2026boundarymodulus`.
