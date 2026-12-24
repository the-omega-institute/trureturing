---
slug: jalan-2026-pinwheel-covering-conjecture-8-1-four-periods
bibkey: jalan2026pinwheelcovering
doi: 10.48550/arXiv.2612.00099
url: https://arxiv.org/abs/2612.00099v1
triage: theorem
motivation_gids:
  - D5/S1/Phase/GoldenBeattyCount.golden_beatty_count
---

# Jalan's Conjecture 8.1 for four distinct periods

## Problem

Aarav Jalan's Conjecture 8.1 proposes
$\delta_k=\sum_{j=0}^{k-2}1/(2^j+1)+1/2^{k-1}$ for $k\ge 2$
and singles out $\delta_4=139/120$ as the first open case. This dossier
concerns $k=4$. An instance is a finite list of positive integer periods.
A schedule assigns one labelled agent to each slot in $\{1,2,3,\ldots\}$.
Two slots $s<t$ assigned to the same agent of period $p$ must satisfy
$p\le t-s$. The real density is the sum of reciprocal periods over agents.
The cutoff is valid when every instance with at most four distinct periods
and density at least that cutoff is schedulable. The claim is that
$139/120$ is the least such real cutoff. [§2](https://arxiv.org/html/2612.00099v1#S2) ·
[Conjecture 8.1](https://arxiv.org/html/2612.00099v1#S8.Thmconjecture1) ·
[Preregistration #44057](https://github.com/the-omega-institute/trureturing/issues/44057)

## Motivation

A team of $x$ agents with common period $a$ contributes $x/a$ to the
density. Floor differences can distribute its assigned slots so that
round-robin use of its agents respects their periods. The frozen
`golden_beatty_count` illustrates the related method of recovering a count
from a floor inequality. The schedule proof uses a rational balanced
calendar with slope $x/a$.

## Gap

Theorem 4.2 supplies the lower bound via instances with densities tending
to $139/120$ from below. The upper guarantee needs to hold at equality,
for arbitrary multiplicities and an unbounded fourth period. The two- and
three-period bounds supply reductions for this step.
[Theorem 4.2](https://arxiv.org/html/2612.00099v1#S4.Thmtheorem2)

## Route

Group agents by period and apply the balanced fold in increasing period
order. Saturation at any stage completes the schedule. The cases
$b\ge15$ and $c\ge35$ reduce to the three- and two-period bounds.
In the remaining range the affine estimate $sd+e\le rd$ and integer team
size $m\ge rd$ give $\lceil sd+e\rceil\le\lceil rd\rceil\le m$.
For the late prefixes, this applies from $\max(33,c+1)$ onward and
the integer checks cover $c<d<33$. Two exceptional prefixes use an
exact fold or a periodic calendar.

Restrict the resulting integer-slot schedule to positive slots. For every
real cutoff below $139/120$, choose a rational between the cutoff and
$139/120$. The rational density limit gives a positive $z$ with
density above that rational. One agent at each of periods $2,3,5$ and
$z$ agents of period $8z+1$ then give the required obstruction.

## Falsifier

A positive-slot instance with at most four distinct positive periods,
density at least $139/120$, and no schedule would refute validity at
the endpoint. A universal scheduling guarantee at any smaller real
cutoff would refute leastness.

## Evidence

`jalan_conjecture_eight_one_four_periods` states the least-cutoff result
as `IsLeast`. Its upper direction uses `four_period_threshold`. Its
lower direction uses `four_period_no_positive_assignment`,
`four_period_values` and `four_period_density_from_below`. The positive-slot
obstruction uses `eight_slot_window` to pick $z+1$ distinct long-agent
labels within span $8z$, where only $z$ labels exist.
[Lean upper and exact statements](../D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound.lean) ·
[Lean lower statements](../D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.lean)

## Triage

The finite certificate covers unsaturated prefixes with
$2\le a<b\le14$, $b<c\le34$, and positive team sizes below their
successive folded capacities. An early endpoint passes for 280,524 of the
280,598 prefixes. The 72 late prefixes take 1,734 direct short checks
over the Lean range. Among these, the affine comparison fails strictly
288 times and holds at equality seven times. The direct short check
succeeds in all 1,734 cases. These checks and the endpoint promotion
are premises of the guarantee for arbitrary finite families.

For $(2,3,5)$ with one agent of each period, the three folds give
$\lceil d/8\rceil$. For $(3,5,7)$ with counts $(1,3,1)$, the
word `ABBABCBABBABR` and rotation of the three period-5 labels give
residual slots spaced 13 apart. The density lower bound forces
$23d\le280m$, hence $d\le13m$, so the fourth team can cover them.
The earlier two- and three-period results serve as inputs, and cases
$k\ge5$ lie outside this claim. [Proof triage in #44057](https://github.com/the-omega-institute/trureturing/issues/44057#issuecomment-7700814182)

## ASSUMED-UNVERIFIED

Literature completeness and priority beyond the source and the bounded
search recorded in #44057 remain unverified.
