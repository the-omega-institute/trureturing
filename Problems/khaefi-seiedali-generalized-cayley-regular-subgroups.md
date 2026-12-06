---
slug: khaefi-seiedali-generalized-cayley-regular-subgroups
bibkey: khaefiseiedali2026generalizedcayley
doi: 10.48550/arXiv.2611.00893
url: https://arxiv.org/abs/2611.00893v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result
---

# Regular subgroups in generalized Cayley graphs

## Problem

Khaefi and Seiedali ask in the second closing Problem on printed page 12
which additional conditions extend the characterization in Theorem 4.7 when
the forbidden set $\omega_\alpha(G)$ is a subgroup.

> If $\omega_\alpha(G)$ is a subgroup of $G$, under what additional conditions
> does the characterization of $(a,b)$-regular subgroups in Theorem 4.7 remain valid?

[Published question](https://arxiv.org/abs/2611.00893v1) · [Preregistration #26988](https://github.com/the-omega-institute/trureturing/issues/26988)

Let $G$ be finite,
$\alpha$ an automorphism with $\alpha^2=\mathrm{id}$, and $H$ a proper
$\alpha$-invariant subgroup. Put $\iota(g)=\alpha(g^{-1})$,
$W=\lbrace\iota(g)g:g\in G\rbrace$ and $\Omega=\operatorname{Fix}(\iota)\setminus W$.
Assume $W$ is a subgroup. For all $a,b\in\mathbb N$, the claimed criterion
for $H$ to be $(a,b)$-regular in some admissible generalized Cayley graph is
the conjunction of
$a\le |H\setminus W|$,
$b\le\min_{x\notin H}|Hx\setminus W|$,
$a$ even or $H\cap\Omega\ne\varnothing$,
and $b$ even or $H$ a subgroup perfect code.

## Motivation

Theorem 4.7 uses an invariant cyclic subgroup of index two. The closing
Problem asks which constraints on the group, involution or subgroup replace
that hypothesis. The answer quantifies over proper invariant subgroups,
including those that are nonnormal or trivial.

## Gap

The source proves the proper normal-subgroup and invariant cyclic-index-two
cases. It credits Seiedali–Akhlaghi–Khosravi for the abelian classification
and antecedents of the reduction. The ordinary Cayley double-coset
construction treats the identity automorphism. The Cayley-sum and coset-graph
results checked have different hypotheses or vertex carriers. The exact
arXiv record lists v1, and the bounded Crossref query found no journal match.
The accessible sources checked supplied no proof of the general twisted
regularity classification.

## Route

For an admissible connection set $S$, the map $y\mapsto\iota(y)x$ is a
bijection from the neighbors of $x$ in $H$ onto $S\cap Hx$. The interior count is characterized by the sizes of
invariant subsets of $H\setminus W$. In the exterior, $\iota$ pairs the
double cosets. Distinct paired double cosets have no forbidden points and
admit uniform selections by cyclic differences. In a stable double coset,
index a point by its row and the row of its image. Twisted translation
identifies the admissible diagonal cells, and the off-diagonal cells have
equal positive size. Cyclic offsets and the diagonal involution give the
local degree criterion. Assemble the block selections across the exterior.

## Falsifier

A counterexample would be a finite group satisfying the displayed hypotheses
with counts meeting all four conditions and no admissible connection set,
or an admissible graph making $H$ regular while violating one condition.
The proof constructs the connection set in the first direction and derives
the capacity and parity conditions from any such graph in the second.

## Evidence

The Lean endpoint `SubgroupRegularSet.result : claim` applies the
minimum-capacity classification to the literal preregistered proposition
from issue #26988. The exact check applies it to the issue proposition and
checks definitional equality. The hypotheses yield both admissibility
conditions $S\cap W=\varnothing$ and $\alpha(S)=S^{-1}$ in the graph
construction. The perfect-code condition separately quantifies its own
admissible connection set with counts $(0,1)$. The compiled endpoint's axiom
closure is `propext`, `Classical.choice` and `Quot.sound`. Its Blueprint
binds the typed `Proved` settlement to this dossier. The four-slot
registration audit remains open for 67 public theorem targets, with zero
compiled registrations. [Registration audit](https://github.com/the-omega-institute/trureturing/issues/26988#issuecomment-7375556797)

## Triage

**Proved.** No additional hypotheses are needed. With arbitrary $W$ of the
specified form, the actual exterior minimum still gives the exact bound.
When $W$ is a subgroup, Lemma 4.1 and Definition 4.4 of the source identify
this minimum with $|H|$ if $W\subseteq H$ and $|H\setminus W|$ otherwise,
recovering the published capacity notation. The obstruction for odd
exterior degree comes from stable blocks with an odd number of rows and no
admissible fixed point. Removing this obstruction also permits degree one.
The first closing Problem asks for all finite groups for which $W$ is a
subgroup for every involutory automorphism. The structural membership
criterion is proved in `TwistedImageNormalizerCriterion.result`. A
parametrization up to isomorphism remains open. The actual-minimum theorem
applies to regularity even in examples outside that class.
[First-Problem dossier](khaefi-seiedali-twisted-image-subgroup-criterion.md)

## ASSUMED-UNVERIFIED

The predecessor Discrete Mathematics 349(2), 114805 was inaccessible in the
checked public sources. Its theorem text and priority remain unverified.
The citing-works query returned HTTP 429. The literature judgment is bounded
to the source, the accessible comparison papers and the returned index
records.
