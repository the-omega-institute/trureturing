---
bibkey: dimitrov2026c9
authors: S. I. Dimitrov
year: 2026
title: "Lower bounds on expressions depending on the functions φ(n), ψ(n) and σ(n), III"
doi: null
url: https://arxiv.org/abs/2606.12484v1
claim: "Conjecture 9 asserts the powered-sum Nesbitt lower bound for every integer n ≥ 2 and k ≥ 1."
strata_touched:
  - D5/S3/Arith/Divisors/DimitrovNesbittC9
license: source-reference
triage: anchor
---

# Dimitrov's powered-sum Nesbitt lower bound

The source introduces the display on page 5 with “For every integers $k\geq 1$ and $n\geq 2$, we have”.
Set $a=\varphi(n)^k$, $b=\psi(n)^k$,
$c=\sigma(n)^k$, $A=a(b+c)$, $B=b(a+c)$, and $C=c(a+b)$. The proposed
inequality is

$$
\frac{A}{B+C}+\frac{B}{A+C}+\frac{C}{A+B}\ge
\frac{5(n-1)^{2k}+5(n^2-1)^k+2(n+1)^{2k}}
{(3(n-1)^k+(n+1)^k)((n-1)^k+(n+1)^k)}.
$$

The bounds on the integers permit natural-number binders. The function values
and $n$ are cast to $\mathbb R$ before powers and divisions. Euler's totient
is `Nat.totient`, the sum over positive divisors is
`ArithmeticFunction.sigma 1`, and `OeisA344695GcdSigmaPsiPrimes.psi`
has the Dedekind prime-power product
$\prod_{p^e\parallel n}p^{e-1}(p+1)$ by `psi_prod`, since $n\ge 2$.
The powers occur in the inner sums as well as in the outer factors.

The argument uses the arithmetic bounds and `mixed_bound` in
`DimitrovLowerBoundsC4C5`, with the latter applied at exponent one to
the already powered values. The normalized analytic bound is supplied by
`DimitrovNesbittC8.normalized_nesbitt_ratio_inequality`. Its Michael Mazur
source-port attribution, immutable source, and Apache-2.0 license are
recorded in the [Conjecture 8 source note](dimitrov2026c8.md).

## Verified locator

[arXiv abstract](https://arxiv.org/abs/2606.12484v1).
[arXiv:2606.12484v1, §2, PDF page 5, Conjecture 9](https://arxiv.org/pdf/2606.12484v1#page=5).
The same statement appears in the [HTML edition](https://arxiv.org/html/2606.12484v1#Thmconjecture9).
