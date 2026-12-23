---
bibkey: banerjee2026congruence
authors: Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui
year: 2026
title: "On congruence conjectures of Andrews and Bachraoui"
doi: 10.48550/arXiv.2604.02239
url: https://arxiv.org/abs/2604.02239v1
claim: "For every nonnegative integer n, the limiting two-color coefficients c(8n+4) and c(8n+6) are divisible by four and eight, respectively."
strata_touched:
  - D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour
  - D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour
  - D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount
  - D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight
license: citation-only
triage: anchor
---

# The limiting two-color congruence

Theorem 1.4 settles Conjecture 1 of Andrews and El Bachraoui
(arXiv:2410.14190v2), also cited in Remark 3 of arXiv:2612.08279v1.
Equation (4.1) separates the contribution of the mock theta series.
The formal proof implements the transformation at each finite coefficient cutoff.
It pairs the odd triples obtained from Watson’s formula and Gauss’s identity.
For a triple (a,d,b) with negative d it uses (−d,−a,b).
For positive d it uses (a,d,−b) when a is less than d−b and (d,a,b) otherwise.
Odd squares modulo eight exclude fixed points.

## The progression 8n+6

Remark 3 of [Andrews and El Bachraoui](https://arxiv.org/pdf/2612.08279v1#page=12)
recalls both conjectures. Theorem 1.5 of Banerjee, Bringmann and El Bachraoui
settles Conjecture 2. Section 5 separates twice the coefficient
at 8n+5 in the prefactor times B(−q) from the coefficient at 8n+6 in qω(q).
The second congruence in Theorem 3.4 of Andrews, Passary, Sellers and Yee
([Ramanujan Journal 43, 347–357](https://doi.org/10.1007/s11139-016-9812-2))
supplies the mock theta congruence in the paper.

The formal proof takes a finite route to both divisibilities. For the main
coefficient, a weighted telescoping sum leaves distinct indices. The even
coefficients of this sum count, modulo two, positive odd triples satisfying
x²+2yz=8n+3 with x distinct from y. A fixed-point-free involution pairs them.

For qω(q), retain the signs in Watson’s expansion. The resulting sum over
positive odd triples ad+b²=8n+6 has two terms per unordered factor pair.
Writing d=a+4z for a<d realizes these pairs as fixed points of the
involution in [Zagier’s proof of the two-squares theorem](https://doi.org/10.2307/2323918).
The fixed points of the coordinate swap yield a count with b²+x²+4z²=8n+6.
Swapping b and x reduces its parity to the diagonal. The same diagonal
occurs in the Lambert correction from the Euler factors.

## Verified locator

DOI: 10.48550/arXiv.2604.02239

URL: https://arxiv.org/abs/2604.02239v1

- Locator: Theorem 1.4 on page 3, equation (4.1) on page 6, Theorem 1.5 and Section 5.
