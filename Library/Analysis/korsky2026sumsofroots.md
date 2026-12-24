---
bibkey: korsky2026sumsofroots
authors: Samuel Korsky
year: 2026
title: Inhomogeneous Approximation by Sums of Roots
doi: null
url: https://arxiv.org/abs/2605.27233v1
claim: "The displayed Taylor-cancellation formula in Conjecture 5.1 seeks a first nonzero correction of order M^{-(dk-1)} for weighted shifted roots, for every d ≥ 2 and k ≥ 1."
strata_touched:
  - D5/S0/Certificates/KorskyTaylorCancellationRefutation
license: citation-only
triage: anchor
---

# Samuel Korsky on approximation by sums of roots

## Verified locator

Samuel Korsky, *Inhomogeneous Approximation by Sums of Roots*, arXiv:2605.27233v1. [Versioned record](https://arxiv.org/abs/2605.27233v1)

Section 5, p. 8, gives Conjecture 5.1 in Taylor-cancellation form. It quantifies over every $d\ge 2$ and $k\ge 1$ and uses positive integer weights, integer shifts and perturbations, a nonzero real $\lambda$, an integer-valued linear polynomial, and infinitely many integers $M$. The remainder is $O_{d,k}(M^{-dk})$. The next sentence says “Equivalently, after absorbing the weights” and asserts $g_{k,d}(N)\ll_{d,k}N^{-(k-1/d)}$ for every sufficiently large $N$. Page 3 defines the gap over independently chosen positive radicands bounded by $N$ and excludes integer sums. [Conjecture and gap assertion](https://arxiv.org/pdf/2605.27233v1#page=8) · [Gap definition and Conjecture 1.2](https://arxiv.org/pdf/2605.27233v1#page=3)

Page 10 states the finite coefficient condition using positive rational weights and rational shifts and perturbations. The coefficients for $d-1\le n\le dk-2$ must vanish, and the coefficient at $n=dk-1$ must be nonzero. Proposition 5.2 concerns the square-root cases $k=2,3,4$. [Finite coefficient condition](https://arxiv.org/pdf/2605.27233v1#page=10) · [Proposition 5.2](https://arxiv.org/pdf/2605.27233v1#page=8)

At $d=k=3$, cancellation through order $M^{-5}$ and positivity force every perturbation to vanish. The result refutes the displayed formula on both integer tails. The proposed unrestricted bound $g_{3,3}(N)\ll N^{-8/3}$ and the uniform-target exponent are outside its scope. [Blueprint](../../Blueprint/D5/S0/Certificates/KorskyTaylorCancellationRefutation.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44756)
