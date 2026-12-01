---
bibkey: gagatsos2026wignerhusimi
authors: Christos N. Gagatsos
year: 2026
title: "Wigner negativity costs phase-space area: A conjectured refinement of the Lieb–Solovej inequality at Rényi order one half"
doi: null
url: https://arxiv.org/abs/2611.30969v1
claim: Section II Conjecture 1 bounds the Wigner absolute mass by the squared integral of the Husimi amplitude divided by 8π.
strata_touched: []
license: citation-only
triage: anchor
---

# Sharp Wigner–Husimi bounds for two families of pure states

For a single-mode state let \(N=\int |W|\) and
\(A=(\int\sqrt Q)^2/(8\pi)\), in the physical quadrature
normalization of Gagatsos. Conjecture 1 asserts \(N\le A\),
with equality precisely for coherent states on the
finite-functional domain. Proposition 2 gives \(N\le2A\).
The following two families satisfy the conjectured coefficient.
[Conjecture 1 and Proposition 2](https://arxiv.org/abs/2611.30969v1)

For a finite or countable coherent superposition
\(\Psi=\sum_j c_j|r_j\rangle\) with summable coefficients, put
\(S=\sum_j|c_j|\), \(T=\sum_j|c_j|^2\), and \(Z=\|\Psi\|^2\).
If at least two coefficients are nonzero and the centres are
pairwise separated by \(d\ge4\sqrt{\log(24/(1-T/S^2))}\),
then \(Z>0\) and the normalized state satisfies
\[
 A-N\ge\frac{S^2-T}{6Z}>0.
\]
Voronoi cells give the lower bound
\(A\ge S^2(1-2e^{-d^2/16})^2/Z\) by accounting for the
Gaussian amplitude lost in other cells. For each conjugate
pair of Wigner cross terms, the cosine has frequency
\(|r_i-r_j|\). Gaussian integration of its absolute-value
Fourier series bounds its contribution by
\((2/\pi)(1+e^{-d^2})\) times the pair's coefficient mass.
The two estimates give the stated strict margin. Absolute
summation in Hilbert norm and in the two \(L^1\) expansions
allows countably many packets.

When all unordered midpoints, including diagonal midpoints,
are distinct, dilating all centres by \(R\to\infty\) gives
\(A\to S^2/T\) and \(N\to1+(2/\pi)(S^2-T)/T\).
For finitely many packets the Gaussian envelopes separate and
each fringe has average \(2/\pi\). The uniformly summable
tails pass these limits to the countable case.

For every fixed Fock cutoff \(n\), every normalized pure state
in the span of levels \(0,\ldots,n\) sufficiently near the
vacuum in phase distance \(\varepsilon>0\) satisfies \(N<A\).
Displacements give the corresponding result around any
coherent state in its displaced cutoff. Quantitative
generalized Wehrl stability bounds \(A-1\) below by a constant
times the squared distance to the coherent orbit. In this
cutoff that distance is at least a positive multiple of
\(\varepsilon^{2n+2}\), using the Poisson tail of coherent
states and the triangle inequality for small displacements.
The Wigner function is a Gaussian times a polynomial whose
coefficients differ from the vacuum coefficients by
\(O_n(\varepsilon)\). Its negative part is supported outside
radius of order \(\varepsilon^{-1/(2n)}\), so \(N-1\) decays
faster than every power of \(\varepsilon\). This includes
perturbations tangent to the coherent orbit.
[Frank–Nicola–Tilli, Theorem 3](https://arxiv.org/abs/2307.14089v3)

The general sharp inequality remains open in the literature
checked.
[Complete proofs and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1176)
