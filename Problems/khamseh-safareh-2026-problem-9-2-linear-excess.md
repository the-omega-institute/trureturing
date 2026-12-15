---
slug: khamseh-safareh-2026-problem-9-2-linear-excess
bibkey: khamsehsafareh2026doublestars
doi: 10.48550/arXiv.2612.18292
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_blowup_linear_excess
---

# Khamseh–Safareh Problem 9.2, linear excess

## Problem

The second sentence of Problem 9.2 asks the following.

> Can colourings on more than $2a+2$ vertices give $R^{3}_{2}(D(a,a))\geq(2+\delta)a$ for some $\delta>0$?

[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2) ·
[Library note](../Library/EdgeLabeling/khamsehsafareh2026doublestars.md)

Here $D(a,a)$ has adjacent centers and two disjoint sets of $a$ leaves.
A three-coloring labels every edge of the complete host by one of three colors.
The Ramsey number is the least host order at which every coloring contains
a copy of $D(a,a)$ missing a color. The copy preserves the tree edges and
may have extra host edges among its vertices. [Definition 1.1](https://arxiv.org/html/2612.18292v1#S1)

## Motivation

The question asks for a fixed positive coefficient of excess above $2a$.
The paper gives a lower bound of $2a+3$ for $a\in\{10,15\}$ and all $a\geq28$.
[Theorem 1.3](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem3)

## Gap

The construction needs more forbidden vertices than an embedding can leave unused.
The Tier 1 source and library screen for the subquestion is recorded with the
proof target. [Issue #44314](https://github.com/the-omega-institute/trureturing/issues/44314)

Three dependent-family source bindings are unresolved under the linked-issue
exception in §3.9. They cover `exists_blowup_avoiding`,
`exists_no_spanning_copy`, and `exists_blowup_linear_excess`. The candidate
Lean readout and its equivalence, variation, sensitivity and dependence proofs
compile. The native binding reports `IE-C050 ClosedTruthReadout`,
`reason=unclassified_form`, `rule=source.unlinked_operand` at
`Classical.choice`. The source-linked enrolled readouts and validated binding
certificates remain outstanding.
[Audit disclosure](https://github.com/the-omega-institute/trureturing/issues/44314#issuecomment-7712135803)

## Route

Set $t=\lfloor(2a+1)/13\rfloor$ and $N=2a+1+t$. Color different residue
classes modulo 14 using the repository's six-leaf coloring and use color
zero within each class. For an eligible pair of centers and an omitted
color, at least $t$ vertices in a common neighbor class are joined to both
centers by that color. Each such vertex is excluded from the image of the
tree. The host has room for only $t-1$ unused vertices when $a\geq13$.

## Falsifier

A copy omitting any one of the three colors in a constructed host with
$a\geq13$ would refute its avoidance clause. A host failing either size
inequality would refute the corresponding arithmetic clause.

## Evidence

`BlowupLowerBound.exists_blowup_linear_excess` proves that every
$a\geq13$ has $N>2a+2$, $28a<13(N+1)$, and a coloring of $K_N$ for which
`HasCopy a` is false. The latter quantifies over all three omitted colors
and all injective vertex maps preserving the tree edges into the
complement of the corresponding color graph.

## Triage

The linear-excess subquestion is proved. The frozen theorem
`RamseyLimit.ramsey_ratio_tendsto` establishes existence of the balanced
three-color limit. The questions about $t\geq4$ and the unbalanced cases
of Question 1.2 in Problem 9.2 remain open here.
[Problem 9.2 limit dossier](khamseh-safareh-2026-problem-9-2-limit-existence.md)

In Problem 9.1, `Problem91.result` gives six as the least count with strict
excess. The lower cases give equality for $2\leq a\leq5$, and
`BlowupLowerBound.exists_no_spanning_copy` gives strict excess for $a\geq6$.
[Problem 9.1 dossier](khamseh-safareh-balanced-double-star-minimum.md)

### What the settlement shows

The result is recorded under GID
`D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_blowup_linear_excess`.
For each eligible pair of centers and omitted color, the common-neighbor
class excludes at least $t$ vertices from the copy. The host slack is
$N-(2a+2)=t-1$, so the class exceeds the slack by at least one vertex.

For every integer $a\geq13$, the avoiding host has order $N>2a+2$.
Restriction to smaller complete hosts preserves avoidance, so
$R^3_2(D(a,a))\geq N+1>28a/13$. This gives $\delta=2/13$ and
$\liminf_{a\to\infty} R^3_2(D(a,a))/a\geq28/13$.
## ASSUMED-UNVERIFIED

The exact numerical value of the balanced three-color limit remains open.
