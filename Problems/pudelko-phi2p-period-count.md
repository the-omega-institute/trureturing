---
slug: pudelko-phi2p-period-count
bibkey: pudelko2025modular
doi: null
url: https://arxiv.org/abs/2510.24882v5
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.conjecture_two
---

# Pudelko Conjecture 2 — period count for the alternating cyclotomic recurrence

## Problem

In *Modular Periodicity of Random Initialized Recurrences*,
arXiv:2510.24882v5, §2, printed pp. 3–4, Conjecture 2 asks for the
number of distinct periods over all initial vectors modulo a positive
integer m for the characteristic polynomial
`Phi_(2p)(x) = sum_{i=0}^{p-1} (-x)^i`, where p is an odd prime.
A period is represented by its least positive period block, with cyclic shifts
identified. Equation (5) gives three rows whose printed conditions overlap.
The example at p=5, m=10 selects the third row when both primes divide m.
The conjecture's quantifiers also include moduli divisible by neither prime.

## Motivation

[Issue #38422](https://github.com/the-omega-institute/trureturing/issues/38422)
specifies the disjoint reading of the three printed rows and completion of
the omitted fourth case. The uniform count is

`(m^(p-1) + (p-1)*(1+gcd(p,m)) + gcd(2,m)^(p-1))/(2*p)`.

## Gap

The checked v5 source presents the count as a conjecture. The bounded
preregistration searches found no prior settlement of this precise
alternating recurrence. The unsigned cyclotomic recurrence and the
paper's Fibonacci-minimum conjecture concern different statements.
Exhaustive publication priority remains unverified.

## Route

Multiplying each solution term by (-1)^n turns the alternating window
sum into an ordinary zero-sum window. Consecutive windows imply
p-periodicity. Every zero-sum word corresponds to a unique solution,
and restricting that solution to the first p-1 indices gives an
equivalence with the paper's full set of initial vectors. The actual
time shift corresponds to negation combined with cyclic rotation.
Chinese remaindering makes all signed rotations actual shifts.
Least periods and cyclic blocks identify precisely the resulting quotient.

The identity fixes m^(p-1) words. The p-1 nonidentity rotations each fix
gcd(p,m) words. Negation fixes gcd(2,m)^(p-1) words. Each of the p-1
nonidentity signed rotations fixes only zero. Burnside's counting
formula then gives the uniform result. The rational case expansion
uses the primality of p and of two to compute both gcd factors.

## Falsifier

A positive modulus and odd prime with a different number of cyclic classes
of actual solutions would contradict the identity. A failure of the shift
conjugacy or the initial-vector equivalence would invalidate the counting route.

## Evidence

`D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.conjecture_two` gives the
cross-multiplied natural-number identity for all odd primes p and
positive m. `equation_five` gives the exact rational four-case
expansion. The overlapping predicates are interpreted exclusively in
accordance with the printed example, and the fourth expression is
`(m^(p-1)-1)/(2p)+1`. Modulus one is included. The separate distribution
by least-period length in the remark is outside these two endpoints.

## Triage

`theorem`. The admission basis is `open-problem-resolution` for the
interpreted count in Conjecture 2 (issue #38422). The proof constructs
the recurrence conjugacy and computes fixed-word cardinalities before
applying the finite-action orbit formula. The module has utility none.

## ASSUMED-UNVERIFIED

The bounded prior-art search does not resolve historical publication priority.
