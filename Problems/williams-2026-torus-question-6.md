---
slug: williams-2026-torus-question-6
bibkey: williams2026twoquestions
doi: null
url: https://arxiv.org/abs/2612.19418v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.result
---

# Williams Question 6 on two-step torus probabilities

## Problem

Williams v1, §5, p. 10, asks “Question 6. Is the following true?”

$$
\mathcal P(\mathcal T^m)=
\operatorname{SymConv}\left\langle
\left(1-\frac r{2m},\left(1-\frac r{2m}\right)^2\right)
\mathrel{\middle|}\exists\text{ an independent }r\text{-cover of }\mathbb Z^m
\right\rangle .
$$

Use the exact-cover meaning from the introduction and §4, with $0\le r\le 2m$ as in Gray–Johnson §5. Independence means that cover vertices have no cover neighbors. Every outside vertex has exactly $r$ cover neighbors. The symmetric convex hull includes both coordinate orders. The question ranges over dimensions $m\ge2$. [Williams Question 6](https://arxiv.org/pdf/2612.19418v1#page=10) · [Gray–Johnson §§2 and 5](https://arxiv.org/pdf/2307.06054v2)

## Motivation

Gray–Johnson Theorem 5 constructs generator points from independent exact grid covers. Together with color symmetry and convexity in their Theorem 4, this gives the hull inclusion that motivates the equality question. The other inclusion is tested here by an explicit coloring in dimension four. [Gray–Johnson §5](https://arxiv.org/html/2307.06054v2#S5) · [Issue #44788](https://github.com/the-omega-institute/trureturing/issues/44788)

## Gap

The torus uses the side length as modulus, following Williams's quotient map. Gray–Johnson §5 prints “mod $m$” in the adjacency sentence while using the $2m$-regular torus. The Lean claim uses even sides $n\ge4$ and the coordinatewise approximation criterion with arbitrary positive tolerance. Each coordinate counts two arrivals remaining in the starting color, with a uniform start within that color and a uniform neighbor choice at each step. Returning to the initial vertex is allowed. [Williams §4](https://arxiv.org/pdf/2612.19418v1#page=8) · [Gray–Johnson §§1 and 5](https://arxiv.org/pdf/2307.06054v2)

## Route

On side 60, color a vertex red if its first coordinate is at least 40 or $x_1+x_2+x_3+2x_4\equiv0\pmod4$, using representatives from 0 through 59. There are 120 classes of each color among the 240 equal-sized classes given by first coordinate and residue. Count walks by the middle vertex to obtain the squared same-color degree sums $5032$ and $3400$. The common denominator on the class space is $120\cdot8^2=7680$. This gives the ordered rates $(629/960,85/192)$. The coloring pulls back to every positive multiple of side 60 with identical rates.

For $L(x,y)=y-5x/4+3/8$ and $t=1-r/8$, the witness gives $-1/768$. The ordinary generator gives $(r-2)(r-4)/64$, and the swap gives at least $1/8$ when $0\le r\le8$. Only $r=3$ can make an ordinary generator negative.

For a putative exact 3-cover with indicator $f$, the operator $3I$ plus the eight lattice shifts sends $f$ to the constant 3. Frobenius for commuting shifts modulo 11 forces each shift by $11e_i$ to fix $f$ because its weighted sum lies between 0 and 11 and $f$ is binary. On the quotient, Frobenius modulo 13 preserves the exact equation under scaling by 13 since its residue is 3 and the same range bound applies. The scales $1,2,4,8,5$ represent the successive powers of 13 modulo 11 and, with both signs, exhaust the nonzero residues. The equations at an outside vertex count 15 cover positions across four coordinate lines. Any two cover positions on one line would violate independence for one of those scales, so the total is at most four. This supplies the exclusion needed for the affine hull bound. [Williams Theorem 5](https://arxiv.org/pdf/2612.19418v1#page=8)

## Falsifier

A different ordered walk count for either color, a failure of the signed steps to describe the torus neighbors, or an independent exact 3-cover of the four-dimensional grid would invalidate a required part of this route.

## Evidence

The settling declaration is `D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.result` of literal type `Not claim`. The witness belongs to the Gray–Johnson region and violates the affine inequality that the proposed hull satisfies. [Lean module](../D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.lean) · [Blueprint](../Blueprint/D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.md)

## Triage

The admitted witness is the preregistered balanced coloring and separating affine functional. The result concerns the equality in Question 6, using $m=4$. Gray–Johnson's hull inclusion is cited from their paper. Determining the full region and classifying exact covers in other dimensions are separate questions. [Issue #44788](https://github.com/the-omega-institute/trureturing/issues/44788) · [Gray–Johnson §5](https://arxiv.org/html/2307.06054v2#S5)

## ASSUMED-UNVERIFIED

The bounded literature review covered Williams, Gray–Johnson, Chau's constructions of exact covers in finite regular graphs, and Krotov's perfect colorings of the two-dimensional grid. It found no prior refutation in those sources. Publication priority beyond that scope remains unverified. [Williams](https://arxiv.org/abs/2612.19418v1) · [Gray–Johnson](https://arxiv.org/abs/2307.06054v2) · [Chau](https://arxiv.org/abs/2501.05854) · [Krotov](https://arxiv.org/abs/2010.15839v4)
