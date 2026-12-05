---
slug: aceska-lort-ripperger-wilcher-two-node-ornaments
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths
---

# Minimum cycle length for two-node ornaments

## Problem

Question 1.10 of Aceska, Lort, Ripperger and Wilcher asks:

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $s=2$ and every positive $p$. Feasibility uses the unshifted weighted
sum of Definitions 1.4 and 1.5 on a finite oriented DDM base. The base order
is free and the cycle labels biject onto the consecutive labels after the base.
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) · [Issue #40020](https://github.com/the-omega-institute/trureturing/issues/40020)

## Motivation

The least length measures how many cycle vertices each component needs when the
whole ornament may use exactly two base labels. The cycles can contribute to
both signed sums without individually balancing them.

## Gap

The paragraph following Question 1.10 already gives the minimum $L=3$ for
$p=4$, $s=2$ via Theorem 1.6. Theorem 2.4 and Figure 5 attain $L=8$ for
$p=1$ at every base order $n\ge 4$. Their cyclic label pattern agrees with
the proof's octagon up to reversal. Example 2.2 attains $L=4$ for $p=2$
using attachment labels $\{1,3\}$. The repository's quadrilateral pair uses
attachment labels $\{1,2\}$.
[After Question 1.10](https://arxiv.org/html/2611.10196v1#S1.SS2.p2) · [Theorem 1.6](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem6) · [Theorem 2.4](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem4) · [Figure 5](https://arxiv.org/html/2611.10196v1#S2.F5) · [Example 2.2](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem2)

The contribution relative to the preprint is the exact classification for
every positive $p$ at $s=2$. It proves optimality of the published lengths
for $p=1$ and $p=2$ and settles the counts beyond $p=1,2,4$ by combining
uniform exclusions with constructions for the relevant classes of $p$.

## Route

The weight at a cycle vertex is its predecessor label minus its successor
label. The two attachment labels are the two internal-weight magnitudes.
Balance on the base is equality of the sums of the cycle labels at positive
and negative weights for each magnitude.

Each magnitude requires at least three vertices. The even total label sum
excludes six vertices and triangular ornaments for counts congruent to two
modulo four. In a seven-vertex candidate only the size-three group can have
unequal sign counts, violating the zero total internal weight. With three
triangles, the larger magnitude is twice the common progression step and
occurs at each midpoint. The three midpoint labels cannot balance at any
base order containing the larger magnitude.

## Falsifier

Any feasible shorter length for one of the claimed minima, or a failure of
attainment at the claimed length, contradicts the classification.

## Evidence

The proof checks finite seeds for the octagon, two quadrilaterals, and four,
five and seven triangles. The repeated four-triangle block uses consecutive
triples oriented forward, reverse, reverse, forward in label order
($F,R,R,F$). It is the $L=3$ specialization of Aceska–Lort–Ripperger,
arXiv:2606.16001v1, Case $s=2$. The proof repeats the block at base order
two and appends shifted copies to the five- and seven-triangle seeds at
base orders ten and twenty-five, respectively.
[Case $s=2$](https://arxiv.org/html/2606.16001v1#S3.SS1.SSS1)

The shifted single quadrilaterals that extend the repository pair use cyclic
label offsets $(1,3,2,4)$. This is the $j=1$ specialization of Table 3 and
Corollary 2.6 of arXiv:2611.10196v1. Each shifted quadrilateral attaches at
label $1$.
[Table 3](https://arxiv.org/html/2611.10196v1#S2.T3) · [Corollary 2.6](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem6)

The weighted-sum correspondence lifts these witnesses to the full joined
graph and gives the lower bounds for every oriented DDM base.

Escape registration remains unresolved. The attempted binding for the
minimum theorem encounters `Nat.decLe` during source extraction, and the
selected shared interfaces require their own bindings.
[Issue #40064](https://github.com/the-omega-institute/trureturing/issues/40064)

## Triage

The minimum is eight for one cycle. It is three for positive multiples of
four and odd counts of at least five, and four for every other positive count.

## ASSUMED-UNVERIFIED

Priority beyond the checked sources is unverified.
