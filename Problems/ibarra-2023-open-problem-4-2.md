---
slug: ibarra-2023-open-problem-4-2
bibkey: ibarra2023plucking
doi: null
url: https://arxiv.org/abs/2311.18059v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality
---

# Ibarra–Landry–Montoya-Vega–Przytycki Open Problem 4.2

## Problem

Open Problem 4.2 asks whether anti-unimodal positive leaf delays on a finite
plane rooted tree always give a unimodal plucking polynomial. Anti-unimodality
means weak decrease to a valley followed by weak increase in left-to-right
leaf order. An endpoint is allowed. Unimodality means weak increase to a
peak followed by weak decrease in the coefficients from degree zero through
the degree of the polynomial. The root-only tree has polynomial 1.
[Open Problem 4.2](https://arxiv.org/pdf/2311.18059v1#page=12) ·
[Section 2.1](https://arxiv.org/pdf/2311.18059v1#page=5) ·
[Issue #44844](https://github.com/the-omega-institute/trureturing/issues/44844)

## Motivation

Theorem 2.3 of the preprint handles anti-unimodal delays on stars. The
project's result for Conjecture 4.1 handles arbitrary ordered delays in
the set of values 1 and 2 on stars. A general plane tree can also expose
new leaves during deletion. [Theorem 2.3](https://arxiv.org/pdf/2311.18059v1#page=6) ·
[Earlier star result](ibarra-2023-star-plucking-unimodality.md)

## Gap

The displayed recurrence in Definition 1.7 sums over leaves of delay one.
Example 1.8 gives a nonzero mixed-delay value of \(q^3\), which resolves the
ambiguity in the prose condition “for any leaf”. Each term multiplies the
recursive polynomial by a power of \(q\) whose exponent counts edges to
the right of the plucked leaf's path to the root. Surviving leaves of delay \(d\)
get delay \(\max(1,d-1)\), and a newly exposed leaf gets delay one.
The sum for a nonempty tree with no eligible leaf is zero.
[Definition 1.2](https://arxiv.org/pdf/2311.18059v1#page=2) ·
[Definition 1.7 and Example 1.8](https://arxiv.org/pdf/2311.18059v1#page=4)

## Route

Take the root branches (r-x-a) and (r-y-z) in that order. At (z),
take the branches (z-u-b) and (z-v-c) in that order. The delays of
\((a,b,c)\) are \((1,1,3)\), with a valley at the left endpoint. The possible
first two plucks are \((a,x),(a,b),(b,a),(b,u)\). The right-edge counts
along those prefixes are respectively \((6,6),(6,2),(2,5),(2,2)\).
After two plucks all current leaves have delay one. Counting complete
plucking orders by total right-edge count gives coefficients \((8,7,8)\)
at indices \((10,11,12)\).

## Falsifier

A strict dip \(8>7<8\) across consecutive indices rules out unimodality.
The nonzero coefficient at degree 12 places the three indices within
the degree bound. A peak at or after 11 would force weak increase from 10
to 11. A peak before 11 would force weak decrease from 11 to 12.

## Evidence

`IbarraOpenProblem42.result` is the negation of the closed universal
assertion. The proof verifies the witness's valley and evaluates the three
coefficients in the Mathlib polynomial model, which counts complete plucking
orders with multiplicity. An independent replay gives \(q^3\) for
Example 1.8. The independent enumeration of the
\(8!\) edge orders gives coefficients \((1,1,2,3,6,7,8,7,8,6,5,2,1)\)
from degrees 4 through 16 and no other nonzero coefficients.
[Lean proof](../D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.lean) ·
[Preregistered witness](https://github.com/the-omega-institute/trureturing/issues/44844)

### Optional lattice realization

On an \(8\times 8\) rectangle, number the top and bottom points left to
right and the side points top to bottom. In the ordered list
\((L_2,L_1,T_1,\ldots,T_8,R_1,\ldots,R_6)\), pair positions
\((1,4),(2,3),(5,16),(6,15),(7,10),(8,9),(11,14),(12,13)\).
Match the bottom points in order to \((L_8,L_7,\ldots,L_3,R_7,R_8)\).

An independent computation checks that the matching is noncrossing and gives
interior horizontal cut counts \((4,4,4,4,4,4,6)\) and vertical cut counts
\((6,4,4,4,4,4,4)\). Both satisfy the bound of eight. Theorem 2.5 of
Dąbkowski, Li and Przytycki therefore gives existence of a Kauffman state
realizing this matching on the \(8\times 8\) lattice.
[Realizability criterion](https://arxiv.org/pdf/1409.4065)

There are no bottom returns. Removing the arcs incident to the bottom gives
the ordered nesting of the witness tree. Its innermost arcs in leaf order are
\((L_1,T_1)\), \((T_6,T_7)\), and \((R_2,R_3)\). The side-to-top arc gets
delay one from the side index 1. The top-to-top arc also gets delay one.
The right-side arc gets delay three from the larger side index, 3.
This identifies the delayed tree using the independent matching computation
and the dual tree and delay rules in Section 3.1.
[Dual tree and delays](https://arxiv.org/pdf/1711.05328)

## Triage

Tier 1. The search recorded in issue #44844 covered the arXiv version,
project issues and dossiers, author and topic queries, and indexed
forward citations. The indexed preprint and journal version of
Hernández and Montoya-Vega's pretzel-link paper cite Ibarra et al. in
their future directions. The recorded search returned no earlier
settlement. [Issue #44844](https://github.com/the-omega-institute/trureturing/issues/44844) ·
[Pretzel-link preprint](https://arxiv.org/abs/2412.20240) ·
[Journal version](https://doi.org/10.18273/revint.v43n2-2025003)

### What the settlement shows

Weak anti-unimodality of the initial leaf delays permits a strict dip in
the polynomial on a general plane tree. In this witness each of the
four two-pluck prefixes leaves an ordinary plucking polynomial, and
their differently shifted contributions together produce the dip.

## ASSUMED-UNVERIFIED

The bounded search did not verify the full text of the indexed 2026 AMS
proceedings version. Publication priority beyond the checked sources
remains unverified. [Proceedings record](https://doi.org/10.1090/conm/834/16686)
