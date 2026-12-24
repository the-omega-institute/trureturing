---
slug: marchwicki-2026-question-4-8-multigeometric
bibkey: marchwicki2026centrecantorval
doi: null
url: https://arxiv.org/abs/2612.25562v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/MarchwickiPeriodicThree.result
---

# The multigeometric clause of Marchwicki's Question 4.8

## Problem

Does there exist a central Cantor set $C$, realized as the achievement set
of a multigeometric series, such that $3/2\in\operatorname{int}(3C)$ and
$2\notin\operatorname{int}(4C)$? Here $mC$ is the $m$-fold Minkowski sum.
[Question 4.8, second clause](https://arxiv.org/html/2612.25562v1#S4.Thmtheorem8)

## Motivation

Theorem 4.6 gives the two centre properties for a central Cantor set.
Proposition 4.7 exhibits a series whose three-term periodic tail starts
at the second term. The second clause of Question 4.8 requires a
multigeometric series from its first term.
[Theorem 4.6](https://arxiv.org/html/2612.25562v1#S4.Thmtheorem6) · [Proposition 4.7](https://arxiv.org/html/2612.25562v1#S4.Thmtheorem7)

## Gap

The full block gives the required example
$C=(21/73)E(156,47,16;1/64)$. The underlying sequence has terms
$(21/73)k_i(1/64)^{n+1}$ at indices $3n+i$, with
$(k_0,k_1,k_2)=(156,47,16)$. Its terms are positive, sum to one, and
each strictly exceeds its remaining tail.

## Route

Put $K=(73/21)\,3C$. The threefold digits cover all residues modulo 64, so
compactness, prefixing and the base-64 grids give $K+\mathbb Z=\mathbb R$.
The hull $[0,73/7]$ restricts the competing shifts of $73/14$ to ten points.
Repeatedly sending a numerator $n$ to $64n-14d$ for a digit $d$ and retaining
only numerators in $[0,146]$ eliminates every competitor in four steps.
The complement of the closed union of nonzero translates gives the centre
neighborhood in $K$.

Subtracting two from each digit coefficient centres the fourfold expansion.
In the exponent-zero convention the first-digit cylinders leave a gap
containing $861/2$. The separation of zero from nonzero digits gives
excluded points at every geometric scale, hence gaps accumulating at 2
in $4C$.

## Falsifier

A failure of strict fast convergence, complete residue coverage,
elimination of competing remainders, or propagation of the fourfold
gaps would invalidate the example.

## Evidence

The Lean declaration `D5/S3/Topology/Measures/MarchwickiPeriodicThree.result`
refutes the universal normalized multigeometric implication. Its fixed
counterexample has an explicit positive scale, positive integer block,
exponent-one term formula, `HasSum` with value one, strict tail inequalities,
and the two interior conclusions for indexed Minkowski sums of its actual
achievement set.
[Lean source](../D5/S3/Topology/Measures/MarchwickiPeriodicThree.lean) · [Issue #45337](https://github.com/the-omega-institute/trureturing/issues/45337)

## Triage

### What the settlement shows

The third-power centre interval can disappear in the fourth power even
when the same three coefficients repeat from the first block. The
residue cover gives the interval specifically at the centre once all
competing translates are excluded. The separated signed digits account
for the fourth-power gaps. Theorem 4.6 and Proposition 4.7 address their
stated examples. The fixed-set classification in the final clause of
Question 4.8 lies outside this result.
[Refutation](../D5/S3/Topology/Measures/MarchwickiPeriodicThree.lean) · [Question 4.8](https://arxiv.org/html/2612.25562v1#S4.Thmtheorem8)

## ASSUMED-UNVERIFIED

Broader publication priority for the full-block counterexample is unverified.
[Fixed source](https://arxiv.org/abs/2612.25562v1)
