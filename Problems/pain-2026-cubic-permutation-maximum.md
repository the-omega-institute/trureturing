---
slug: pain-2026-cubic-permutation-maximum
bibkey: pain2026cubicmaximum
doi: 10.5281/zenodo.24472869
url: https://math.colgate.edu/~integers/aa125/aa125.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/PainCubicMaximum.result
---

# Pain’s cubic maximum over the symmetric group

## Problem

Jean-Christophe Pain states the cubic conjecture in §3.1, p. 7, of
*Maxima of Partial Sums over the Symmetric Group*, Integers **26** (2026), A125.

> A brute-force numerical verification over the symmetric group Sₙ for a few values of n confirms that the global maximum seems to be always achieved within this family.

With the family defined by equation (3), the finite claim is that for every
integer $n\ge2$ there exists an integer $s$ with $1\le s\le\lfloor n/2\rfloor$
such that
\[
  \forall \sigma\in S_n,\quad
  \sum_{i=1}^{n}(i-\sigma(i))^3\le
  \sum_{i=1}^{n}(i-\sigma_{n,s}(i))^3,
  \qquad \sigma_{n,s}=(s+1,\ldots,n,s,s-1,\ldots,1).
\]
Here $S_n$ consists of bijections of $\{1,\ldots,n\}$. At $n=1$ the family
has no admissible $s$, and the sole permutation has score zero as in Table 1.
[Journal PDF](https://math.colgate.edu/~integers/aa125/aa125.pdf) ·
[Library note](../Library/PermutationPatterns/pain2026cubicmaximum.md)

## Motivation

The candidate family replaces a search over all $n!$ permutations by a
maximization over at most $\lfloor n/2\rfloor$ explicitly specified permutations.

## Gap

Pain’s equation (4) evaluates each candidate, and Table 1 illustrates the
family for small sizes. The earlier continuous uniform-marginal bound and
extremizer concern a different feasible set. The literature screen in the
preregistration found no exact finite proof among the sources inspected.
[Preregistration #35761](https://github.com/the-omega-institute/trureturing/issues/35761) ·
[Continuous analogue](https://doi.org/10.1080/10920277.2017.1282876)

## Route

The gain from swapping images $a,b$ in rows $i<j$ equals
$3(j-i)(b-a)(i+j-a-b)$. Its nonpositivity gives two pair inequalities for
maximizers. While removing the least remaining image, those inequalities
force endpoint removal. A singleton counts as a left removal. The inequalities
forbid a right removal immediately after a left removal, so the right removals
form an initial block of size $s$. If $s>0$, the final right step gives
$3s\le n+1$. When $n\ge3$, the $s=1$ candidate has
positive score and excludes the identity. When $n=2$, the transposition
attains zero, the same score as the identity.

## Falsifier

A permutation scoring strictly above every admissible candidate would
refute attainment. A maximizer outside the stated family for $n\ge3$ would
refute the structural strengthening.

## Evidence

`D5/S3/Combinatorics/Permutation/PainCubicMaximum.result` gives
the singleton score, family attainment, and the necessary shape of every
maximizer for $n\ge3$. Subtracting one from each row and image index takes
equation (3) to the two branches of `IsShiftReverse` and preserves each
signed difference. The Scribe declaration links this result to the dossier
with `ResolutionKind.Proved`.
[Lean proof](../D5/S3/Combinatorics/Permutation/PainCubicMaximum.lean)

## Triage

Tier 1 external conjectural claim.

### What the settlement shows

The exchange inequalities give the endpoint deletion order and force each
maximizer for $n\ge3$ to have the stated form with $1\le s$ and
$3s\le n+1$. The conclusion is a necessary restriction on the parameter.
Together with family attainment for $n\ge2$, the theorem justifies finding
the finite cubic maximum by comparing the scores in Pain’s equation (4).
The exact optimal parameter and the separate fifth-power and general
odd-power questions in §3.2 and §3.3 are outside the checked theorem.

## ASSUMED-UNVERIFIED

Worldwide literature completeness and priority are unverified.
