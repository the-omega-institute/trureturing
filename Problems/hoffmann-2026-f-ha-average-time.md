---
slug: hoffmann-2026-f-ha-average-time
bibkey: hoffmann2026parity
doi: null
url: https://arxiv.org/abs/2610.14026v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result
---

# Exact average classification times of Hoffmann's F and HA

## Problem

Rolf Hoffmann, *Towards New Parity Rules with Asynchronous Updating Inspired
by Fatès’s Rule*, arXiv:2610.14026v1, Section 4.1, p. 8, writes:

> Until now it is not clear whether $T_{avr}$ of F and HA are exactly the same.

For every positive odd $n$, start with a uniform binary configuration on
$\mathbb Z/n\mathbb Z$. Each microstep selects a uniform site independently.
For $(L,Z,R,Q)=(x_{i-1},x_i,x_{i+1},x_{i+2})$, F flips the middle pair when
$L\ne Z$ or $R\ne Q$, and HA flips it when $L\ne Z$ or
$(Z=R\land R\ne Q)$. Inactive selections consume one microstep.
The first hitting time of either homogeneous configuration is zero if
the initial configuration is homogeneous. The question in issue #36261
is whether the two extended nonnegative expectations are equal for every
positive odd size, under the uniform distribution on all $2^n$ configurations.

## Motivation

The simulated classification-time curves in Section 4.1 are very close.
An exact comparison requires the first-hitting-time expectations in the
original microstep units, including inactive site choices.

## Gap

The source supplies explicit transition matrices and leaves the equality
question open. The bounded literature search reported in issue #36261
found no matching resolution in the searched arXiv versions, exact-title
and identifier searches, or site-indexed MathDB and formal-conjectures
searches. Semantic Scholar citation access returned HTTP 429.
The unrestricted correctness of the rule family is the distinct
preregistration #25361.

## Route

Let $u(x)$ be the indicator of nonhomogeneity and $P$ the averaging
operator over all seven selected sites. The survival probability after
$t$ steps is $(P^t u)(x)$, since both homogeneous states are absorbing.
The expected first hitting time is the sum of those probabilities over
$t\ge 0$.

For the rotation representatives of the odd-parity configurations, with
the leftmost bit most significant, the rational values are as follows.

| Representative | F | HA | F site choices | HA site choices |
|---:|---:|---:|---|---|
| 1 | 63/2 | 63/2 | 4, 2, 0 | 4, 2, 0 |
| 7 | 28 | 28 | 2, 0 | 2, 0 |
| 11 | 1979/64 | 63/2 | 3, 2, 0 | 3, 2, 0 |
| 13 | 1979/64 | 371/12 | 6, 5, 1 | 6, 5, 1 |
| 19 | 911/32 | 28 | 3, 0 | 3, 0 |
| 21 | 9891/320 | 154/5 | 4, 3, 0 | 4, 3, 0 |
| 31 | 21 | 21 | 0 | 0 |
| 47 | 1841/64 | 343/12 | 1, 0 | 1, 0 |
| 55 | 247/8 | 63/2 | 2, 1, 0 | 1, 2, 0 |
| 127 | 0 | 0 | empty | empty |

The site choices are zero-based schedules reaching homogeneity.
Rotating a schedule and its initial word together preserves the update
law. Complementing the initial word complements every successive word.
All nonhomogeneous labelled states therefore have a positive-probability
schedule of at most three selections. Padding after absorption gives
probability at least $7^{-3}$ of absorption in each block of three
selections independently of the current state. The bound
$P^{3k}u\le (342/343)^k$ follows by conditioning.

The value function $h$ uses this table after complementation of even
parity words and canonicalization by rotation only. On every labelled
state it satisfies $h=u+Ph$ and $0\le h\le32u$. Thus
$\sum_{t<m}P^t u + P^m h=h$, with the remainder at $m=3k$ bounded
by $32(342/343)^k$. Nonnegative partial sums are bounded by $h$.
Taking the limit identifies $h$ with the actual finite expectation.
All 128 configurations have equal weight, including both zero-time
homogeneous states.

## Falsifier

At size seven the values are $T_F=146363/5120$ and
$T_{HA}=9163/320$, with $T_{HA}-T_F=49/1024>0$.

## Evidence

The canonical Lean source is
`D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.lean`.
Its claim is universal over positive odd sizes. The finite checks use the
native site update on all labelled states, the rational first-step
equations, the three-step survival bound and the arithmetic mean.
The proof also verifies absorption at homogeneous states, the geometric
bound and the limit of the telescoping identity. The rotation-only rows
agree with Tables 11(II) and 12(II) of the source.

## Triage

Tier 1 published question, refutation target #36261.

### What the settlement shows

- The universal exact equality is refuted by
  `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result`
  at $n=7$.
- The difference arises despite both rules fixing homogeneous states and
  both having positive absorption paths of length at most three on this
  ring. The mean includes each inactive selection and each labelled initial
  configuration.
- The exact time relation for general sizes and asymptotic growth remain
  open within this settlement.

## ASSUMED-UNVERIFIED

The literature search described above was bounded. Publication priority
for the exact seven-cell comparison remains unverified.
