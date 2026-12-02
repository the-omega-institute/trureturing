---
bibkey: xi2020kloostermanhecke
authors: Ping Xi
year: 2020
title: When Kloosterman sums meet Hecke eigenvalues
doi: 10.1007/s00222-019-00924-y
url: https://arxiv.org/abs/1801.07658v3
claim: Conjecture 2.2 asks for a logarithmic saving in the signed sum of Kloosterman sums times Hecke eigenvalues over all integer moduli.
strata_touched: []
license: citation-only
triage: anchor
---

# Xi's signed Kloosterman–Hecke correlation

For a fixed primitive cusp form \(f\), Conjecture 2.2 asks for
\[
\sum_{n\le X}\lambda_f(n)\operatorname{Kl}(1;n)
  = O_f\bigl(X(\log X)^{-2018}\bigr).
\]
The conjecture concerns all integer moduli. Li–Zhong still state
it as open and distinguish their sieve-weighted cancellation
under Hecke restrictions from the mixed signed sum.
[Xi, Conjecture 2.2](https://arxiv.org/html/1801.07658v3#S2.Thmconjecture2)
[Li–Zhong, §1](https://arxiv.org/abs/2611.12500)

## Signed cancellation on prime-power strata

Let \(m\) range over odd squarefree integers in \((M,2M]\)
and \(q\) over odd primes in \((Q,2Q]\). For any fixed integer
\(k\ge2\) and arbitrary complex coefficients,
\[
\left|\sum_{(m,q)=1} a_m b_q\operatorname{Kl}(1;m q^k)
       \mathbf 1_{m q^k\le X}\right|
 \ll_{k,\varepsilon}
 M^\varepsilon (Q+M^2)^{1/2}\|a\|_2\|b\|_2 .
\]
The bound is uniform in the sharp cutoff \(X\) and saves
\(Q^{\eta/2-\varepsilon}\) relative to the scale
\((MQ)^{1/2}\|a\|_2\|b\|_2\) when
\(Q^\eta\le M\le Q^{1-\eta}\). For \(k=2\) the adjoint
Rankin–Selberg bound applies to the prime coefficients
\(\lambda_f(q^2)\). In particular at \(M=Q^{1/2}\) the
signed Hecke sum on this stratum is
\(O_{f,\varepsilon}(Q^{5/4+\varepsilon})\).

Stationary phase evaluates the factor at \(q^k\) in the
Chinese-remainder factorization. Additive reciprocity
moves both branches into trace functions periodic modulo
\(m\) times an exactly separable phase. For odd \(k\),
quadratic reciprocity also moves the Gauss weight into a
tame twist at primes dividing \(m\). Completing the paired
trace functions modulo \(\operatorname{lcm}(m,m')\)
gives a square-root bound at primes dividing only one
modulus and allows all resonances at shared primes.
A divisor bound sums the shared-prime contribution.
The large squarefree-factor estimate required for the
all-integer conjecture remains open.

[Fouvry–Kowalski–Michel, §10.3](https://arxiv.org/abs/1207.0617)
[Gelbart–Jacquet, adjoint lift](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/)
[Complete proofs and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1217)
