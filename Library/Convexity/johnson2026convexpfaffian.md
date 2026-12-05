---
bibkey: johnson2026convexpfaffian
authors: William Johnson
year: 2026
title: Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds
doi: 10.48550/arXiv.2610.24371
url: https://arxiv.org/abs/2610.24371v1
claim: Theorem 3.2 proves coefficientwise nonnegativity of the interval Pfaffian polynomial, and Conjecture 7.1 asks for the Pfaffian bound for every perfect matching under a positive nonincreasing log-convex kernel.
strata_touched:
  - D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial
  - D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound
license: citation-only
triage: anchor
---

# Interval Pfaffians and matching bounds

## Verified locator

Conjecture 7.1, p. 14, and Theorem 3.2, pp. 5-6.

https://doi.org/10.48550/arXiv.2610.24371

https://arxiv.org/abs/2610.24371v1

Lemma 2.1 is the interval decomposition of upper entries by padded mixed
differences. Theorem 3.2 proves that each coefficient of the integer
polynomial for the interval-generated Pfaffian is nonnegative. The signed
expansion uses one factor for each oriented pair in a perfect matching and
the sign `(-1)^crossings`. [Versioned paper](https://arxiv.org/pdf/2610.24371v1)

Conjecture 7.1, on printed page 14, assumes positivity, antitonicity and
log-convexity on the positive half-line. It compares the Pfaffian on an
increasing real tuple of even length with the positive product of any
perfect matching. Theorem 1.1 supplies the rainbow-matching bound in a
setting that includes this kernel class. [Conjecture 7.1](https://arxiv.org/pdf/2610.24371v1#page=14)

## Upstream Lean source

The interval-polynomial supplier adapts William Johnson's Apache-2.0
development at commit `e09d0d825c7609530eeb36f32965f35e2c7d8687`. It uses
the finite-set signed Pfaffian expansion and generalizes the coefficient
decomposition to commutative rings. Retire this port when an equivalent
coefficient and telescoping interface is available in the project's pinned
dependency closure. [Upstream source](https://github.com/wlpjohnson-math/convex-pfaffian-positivity-lean/tree/e09d0d825c7609530eeb36f32965f35e2c7d8687) · [License](../../docs/reports/licenses/johnson-pfaffian-apache-2.0.md)
