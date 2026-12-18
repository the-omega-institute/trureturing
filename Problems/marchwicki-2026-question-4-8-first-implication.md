---
slug: marchwicki-2026-question-4-8-first-implication
bibkey: marchwicki2026centrecantorval
doi: null
url: https://arxiv.org/abs/2612.25562v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/MarchwickiOddCentre.result
---

# The first implication in Marchwicki's Question 4.8

## Problem

For odd $p\geq 5$ and a central Cantor set $C\subseteq[0,1]$, does
$p/2\in\operatorname{int}(pC)$ imply $(p+1)/2\in\operatorname{int}((p+1)C)$?
Here $mC$ is the $m$-fold Minkowski sum. [Question 4.8](https://arxiv.org/html/2612.25562v1#S4.Thmtheorem8)

## Motivation

The question asks whether a centre interval persists when one copy of $C$
is added to the sum.

## Gap

For every admissible $p$, a normalized fast-convergent positive series
gives an achievement set $C$ with a centre interval in $pC$ and gaps
accumulating at the centre of $(p+1)C$.

## Route

Write $b=p+1=2s$ and $N=b^3$. Use the three geometric weights
$b^2(b-1), b(b-1), b+1$ at ratio $1/N$. Normalization gives an achievement
set $D$ of total one. The digits of $pD$ cover all residues modulo $N$,
so the closed integer-translate cover and Baire category give interior.
The signed digits for $bD-s$ have an isolated zero digit and a gap below
the maximal digit cylinder. The gap recurs under every power of $1/N$.

Choose an interior point $0<u<1/2$ of $pD$ by prefixing zero digits, and
set $\lambda=1/(b-2u)$. Prepending $1-\lambda$ to the sequence for
$\lambda D$ moves $u$ into the centre of $pC$. The branch with exactly
$s$ copies of this first term is isolated near the centre of $(p+1)C$,
so the gaps in $bD$ persist there.

## Falsifier

Any failure of strict fast convergence, complete residue coverage,
signed-digit separation, or isolation of the central branch would
invalidate the construction.

## Evidence

The declaration `D5/S3/Topology/Measures/MarchwickiOddCentre.result` is
the closed negation of `claim`. The proof constructs an indexed series
for every odd $p\geq 5$ and uses its $p=5$ instance to discharge the
literal negation. [Lean source](../D5/S3/Topology/Measures/MarchwickiOddCentre.lean) · [Issue #45323](https://github.com/the-omega-institute/trureturing/issues/45323)

## Triage

The counterexample family varies $C$ with $p$. Question 4.8 also asks
about a multigeometric example at $p=3$ and about the powers of a fixed
central Cantor set.

## ASSUMED-UNVERIFIED

Publication priority beyond the fixed paper and searched repository scope remains unverified. [Fixed source](https://arxiv.org/abs/2612.25562v1)
