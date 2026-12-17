---
slug: guday-sahin-2026-conjecture-1
bibkey: gudaysahin2026conditional
doi: 10.5281/zenodo.18154045
url: https://math.colgate.edu/~integers/aa5/aa5.pdf
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result
---

# Güday–Sahin Conjecture 1

## Problem

Let $0<r<m$ be integers. Take arbitrary real coefficient rows with
$a_{i,0}=1$ and real initial values $q_0,\ldots,q_{m-1}$. Define $q_n$
for $n\ge m$ by $q_n=\sum_{j=1}^{m}a_{n\bmod r,j}q_{n-j}$, as in
equation (1). Conjecture 1 asks for signs giving
$q_n=\sum_{j=1}^{m}A_{jr}q_{n-jr}$. The formal claim uses $n\ge mr$,
the natural range of the displayed lags. For
$d=0,r,\ldots,mr$, the coefficient $A_d$ is the sum of independently
signed products $\prod_{i=0}^{r-1}a_{i,\ell_i}$ over vectors with
$0\le\ell_i\le m$, $\sum_i\ell_i=d$, and
$\ell_i\not\equiv\ell_0+i\pmod r$ for every $1\le i<r$.
[Conjecture 1, p. 16](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=16) · [Equation (1), p. 2](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=2) · [Example 4, p. 11](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=11)

## Motivation

The proposed formula would give a uniform way to compute a recurrence on
each residue class from the original rows.
[Preregistration #43339](https://github.com/the-omega-institute/trureturing/issues/43339)

## Gap

The paper's equation (2), citing Panario et al., gives a
constant-coefficient decimation recurrence. Conjecture 1 prescribes
specific signed sums and lag ranges.
[Equation (2), p. 2](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=2) · [Panario et al., Theorem 2](https://doi.org/10.1016/j.amc.2014.05.108)

## Route

Take $r=4$, $m=5$, initial values $(2,1,2,2,2)$ and positive-lag
entries all equal to $2$ except $a_{1,3}=3$, $a_{1,4}=5$ and
$a_{3,1}=7$. Strong induction on the integer recurrence gives odd $q_n$
exactly for $n\equiv1\pmod4$. The admitted products have exactly two
odd terms in degree $4$ and none in degrees $8,12,16,20$.
The two vectors at degree $4$ are $(0,3,0,1)$ and $(0,4,0,0)$.
Both signs are $1$ modulo $2$.

## Falsifier

Every signed coefficient used by the proposed recurrence is even. For
any proposed start $s\in\mathbb N$, the signed formula at $n=4(s+5)+1$
would equate an odd integer with an even integer. The integer-to-real
cast is injective and preserves both recurrence expressions.

## Evidence

`D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result` has the literal
type `¬ claim`. Its proof uses the arbitrary-start contradiction for the
same cast rows and sequence. The axiom closure is `propext`,
`Classical.choice` and `Quot.sound`.
[Lean](../D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.md)

## Triage

### What the settlement shows

For the fixed witness, every sign assignment fails at every index
$n\ge20$ with $n\equiv1\pmod4$. Permitting an arbitrary finite starting
index leaves the contradiction in force. The constant-coefficient
decimation result cited in equation (2) applies independently. Section
3.2 poses a separate coefficient-count conjecture.
[Equation (2), p. 2](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=2) · [Conjecture 2, p. 18](https://math.colgate.edu/~integers/aa5/aa5.pdf#page=18)

## ASSUMED-UNVERIFIED

Worldwide priority is unverified. The source search found no prior
settlement specific to Conjecture 1 in the checked journal, archive,
author and bibliographic records. OpenAlex returned HTTP 429.
[Preregistration #43339](https://github.com/the-omega-institute/trureturing/issues/43339)
