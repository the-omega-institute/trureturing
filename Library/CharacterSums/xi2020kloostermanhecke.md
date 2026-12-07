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

## A quadratic large sieve for the all-integer reduction

Write \(n=dm\), where \(d\) collects the full two-part and
repeated odd prime powers, and \(m\) is odd and squarefree.
The Weil and Rankin–Selberg bounds permit \(d\) to be cut at
a power of \(\log X\). For each retained \(d\), an exact
periodized smooth representative sum writes the factor at
\(m\) as a sum of quadratic symbols \(\bigl(\frac{t^2-4}{m}\bigr)\).
Additive reciprocity leaves a smooth phase and a bounded
weight on the reduced classes of \(m\bmod d\).

Write \(t^2-4=D_t r_t^2\) for \(t\ge3\), with \(D_t\) the
positive fundamental discriminant. For the smoothed inner
\(m\)-sum \(A_t\) on \(m\asymp Y\), normalized by \(m^{-1/2}\),
the sum of \(|A_t|^2\) over \(D_t\le H\) and \(t\ll Y\)
is \(\ll (H+Y)Y^\varepsilon\), with a factor
\(B_d^2\varphi(d)\) for reduced residue-class weights bounded
by \(B_d\). Möbius inversion retains the coprimality with
\(r_t\). Pell units bound repetitions of a fundamental
discriminant and Heath–Brown's quadratic large sieve applies
to the remaining squarefree coefficients.

This gives a power saving for short traces
\(t\le Y^{2/3-\delta}\). On \(t\asymp Y\), discriminants
\(D_t\le Y^{10/9}\) contribute
\(\ll B_d\sqrt{\varphi(d)}Y^{5/6+\varepsilon}\).
More generally, the terms with \(D_t\le H\) contribute
\(\ll B_d\sqrt{\varphi(d)}Y^\varepsilon(H^{3/4}+Y^{5/6})\),
which saves a power for \(H\le Y^{4/3-\eta}\).
The proof allows the sharp original modulus cutoff.
A positive proportion of the long traces have
\(r_t=1\) and \(D_t\asymp Y^2\). Cancellation across that
high-conductor family with the actual CRT weights is still
needed for the full mixed sum.

[Heath–Brown, Corollary 1](https://doi.org/10.4064/aa-72-3-235-275)
[Complete proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1217#issuecomment-7335520612)

## Farey compression for the long traces

Dissect the representative \(t/m\) by the half-open mediant
arcs of Farey order \(\lfloor\sqrt Y\rfloor\), where \(m\asymp Y\)
is odd and squarefree. On the arc about \(b/a\), put
\(g=(a,m)\), \(k=m/g\), and \(v=(at-bm)/g\).
The quadratic symbol at \(k\) has numerator
\(v^2-4(a/g)^2=O(Y/g^2)\). The local symbol at \(g\),
the reciprocal phase, and the sharp moving interval in \(k\)
remain in the exact grouped formula.

For \(a\le B\) the signed sum is bounded by
\[
O_{f,\varepsilon}\bigl(\tau(d)\sqrt d\,
Y^{3/4+\varepsilon}B^{3/2}\bigr).
\]
Thus \(B\le Y^{1/6-\delta}\) gives a power saving with fixed
\(\delta>0\), including some traces with original fundamental
discriminant of order \(Y^2\). At fixed \(a/g\), repetition of
a fundamental discriminant is bounded by counting quadratic
ideals of fixed norm and units. A quadratic large sieve over
the primitive characters then bounds the inner maximal
interval sums.

With the two-part and repeated prime powers truncated at a
power of \(\log X\), the remaining weighted aggregate over
larger Farey denominators is equivalent to the original
logarithmic bound. Cancellation in that aggregate remains open.
[Exact dissection, estimates and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1217#issuecomment-7339436540)

## Completing the large common-divisor sector

For each trace in the Farey partition, let \(a\) be the center
denominator and \(g=\gcd(a,m)\). Uniformly over sharp subintervals
of \((Y,2Y]\), the signed squarefree portion with \(g>G\) is
\(O_{f,\varepsilon}(\tau(d)Y^{3/2+\varepsilon}G^{-3/2})\).
This gives a power saving for \(G\ge Y^{1/3+\delta}\).
For the rows \(a=g>G\), the sharper bound is
\(O_{f,\varepsilon}(\tau(d)Y^{1+\varepsilon}G^{-1/2})\).

For fixed \(a,g,k,v\), the center numerator lies in one class
modulo \(a/g\). Write it as \(b=b_0+(a/g)s\). The relevant
neighbor denominator is the lift of \(\pm b^{-1}\) to \((A-a,A]\).
The sharp endpoint condition becomes a cyclic interval in the
lift coordinate modulo \(g\). Complete that interval additively.
The linear phase in \(s\) and the split Jacobi factor give a
mixed-character Weil bound at every odd prime dividing \(g\),
including primes dividing \(a/g\). The Rankin–Selberg second
moment supplies the final summation. The full signed conjecture
still requires the high-denominator sector with small \(g\).
[Proof and exact checks](https://github.com/the-omega-institute/trureturing-requests/issues/1217#issuecomment-7361790188)
[Fu–Wan, Theorem 4.6](https://arxiv.org/html/1303.3650v3#S4.Thmtheorem6)

## Selected high-denominator Farey rows over factorable squarefree moduli

For $A=\lfloor\sqrt{Y}\rfloor$, consider reduced centers with
$A/8\leq a\leq A/4$ and $g=1$. At each denominator select at most $S$
signed nonzero offsets $|v|\leq 3A/4$ coprime to $a$, with fixed bounded
weights independent of the squarefree modulus $m$. The exact CRT phase
becomes an additive Fourier kernel on the inverse residue classes
of two coprime factors of $m$. Additive orthogonality gives the bilinear
operator bound for arbitrary composite denominators, and dyadic intervals
handle the sharp product cutoff. All selected traces lie strictly inside
their actual Farey arcs.

For odd squarefree $m\in(Y,2Y]$ whose largest-prime cofactor satisfies
$m/P^+(m)\geq L$, where $2\leq L$ and $L^3<Y$, the independently
reviewed estimate is
\[
O_f\bigl(\tau(d)\sqrt{d\varphi(d)}\,S Y L^{-1/2}\log^2(2Y)\bigr).
\]
Here $d$ is the coprime repeated-prime-power and two-part cofactor. The
bound retains its Kloosterman factor, Hecke coefficients, and all Jacobi
symbol zeros. If $(a,d)=1$, the extra $\sqrt d$ factor can be omitted.
Unique ordered factorization extends the estimate beyond semiprimes.
The full offset aggregate, prime or small largest-prime cofactor, and
nonunit small-$g$ denominator sectors remain open.

[Analytic proof, independent review and extensions](https://github.com/the-omega-institute/trureturing-requests/issues/1217#issuecomment-7406500482)
