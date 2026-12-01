---
bibkey: johnsonravi2026additive
authors: Laura Johnson and Ananthakrishnan Ravi
year: 2026
title: "The additive triple spectrum in F_3^n"
doi: 10.48550/arXiv.2611.37848
url: https://arxiv.org/abs/2611.37848v1
claim: "The paper defines the ordered additive triple count r(A,B,B) in F_3^n, gives the lower construction in Proposition 5.1 and the endpoint residue cases in Remarks 5.4–5.5, and poses Problem 7.1 for the sharp mixed maximum. For four and five shifts, the two-direction plane argument gives the sharp upper bound."
strata_touched:
  - D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result
license: CC-BY-4.0
triage: anchor
---

# Johnson–Ravi additive triple spectrum

Laura Johnson and Ananthakrishnan Ravi, *The additive triple spectrum in F₃ⁿ*, arXiv:2611.37848v1, 27 November 2026. The paper studies the number of ordered triples $(a,b,b')\in A\times B\times B$ satisfying $a+b=b'$ and denotes its attainable spectrum by $r_n(s,t)$.

## Verified locator

- DOI: 10.48550/arXiv.2611.37848
- Versioned HTML: https://arxiv.org/html/2611.37848v1#S7.Thmtheorem1.2
- Versioned landing page: https://arxiv.org/abs/2611.37848v1

## Source statements

Problem 7.1 asks whether, for $4\le s<N/3$, $h=h_s=3^k$, $0<t<N$, $h\nmid t$, and $t=mh+r$ with $0<r<h$, the maximum $g_n(s,t)$ equals

$$s(t-r)+r^2-(h-s)\max\{0,r-h/3,2r-h\}.$$

Proposition 5.1 supplies the displayed lower bound. Theorem 5.3 supplies the general upper bound $\min\{t^2,st-s+1\}$. Remarks 5.4 and 5.5 settle the residues $r=1,h-1$ and the case $s=4$, $r=6$ when $h=9$. Proposition 7.4 excludes a deficit of one for a single shift at multiples of three. At residues three and six, a trivial stabilizer forces a deficit of at least $2(s-1)$. With a stabilizer of order three, every overlap is a union of stabilizer cosets, so at least $s-3$ shifts each lose three or more pairs. The resulting bounds match the construction at both sizes. Theorem 4.2 also gives the value $st$ at residue zero.

## Four and five shifts

The new result fixes two independent nonzero directions $u,v$ in a nine-point affine plane. For $s=4$ the maximizing shifts may be chosen as $0,u,-u,v$, and for $s=5$ as $0,u,-u,v,-v$. The nine-point occupancy deficits are computed for every occupancy $m$, and their subadditivity across affine cosets gives the sharp upper bound. Full cosets together with one extremal partial coset attain it. In the published scope $n\ge3$, $0<t<3^n$, $s\in\{4,5\}$, and nonzero $r=t\bmod 9$, the value is

$$s(t-r)+r^2-(9-s)\max\{0,r-3,2r-9\}.$$

Beyond the small and complementary endpoints, the sharp upper coverage extends to residues $2,4,5,7$ for both sizes. The argument uses the two largest nonzero direction scores and therefore applies here to four and five shifts.
