---
slug: baumeler-tselentis-wolf-2025-correlation-lift
bibkey: baumelertselentiswolf2025graphical
doi: 10.1016/j.jlamp.2026.101133
url: https://arxiv.org/abs/2511.22552v1
triage: theorem
motivation_gids:
  - D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfSourceDigraphPolytope.kefalopodaPolytope
---

# Weak and definite causal correlations

## Problem

Baumeler, Tselentis and Wolf, *Graphical Tests of Causality*, Section 6,
ask whether the set of weakly causal correlations equals the set of causal
correlations, i.e., whether $P_n^{\rm causal}=\widetilde{P}_n^{\rm causal}$
holds in general. Both editions define the weak set using
the graph-facet lift in Definition 14. The question was preregistered in
[#39883](https://github.com/the-omega-institute/trureturing/issues/39883).
[arXiv v1, p. 28](https://arxiv.org/pdf/2511.22552v1#page=28) ·
[Journal, p. 15](https://dipot.ulb.ac.be/dspace/bitstream/2013/412925/1/doi_396569.pdf#page=15)

## Motivation

Each publicly labelled sender–receiver arc carries two real probabilities,
one for each binary input. The output-one probability is the complement.
The equality concerns all such tables for each natural $n\geq2$.

## Gap

Issue #20672 settles the graph equality from Definition 13 and explicitly
excludes the operational lift. The literature search recorded in #39883
found no settlement of the Section 6 question within its scope.

## Route

- `causal` implements Definition 7, Eq. (37). The coefficient
  $\lambda_r$ is a normalized first-party distribution, shared by each
  receiver column. The first conditional law is input independent.
- `IsGraphFacet` uses a nonzero normal, a valid supporting halfspace and
  a nonempty tight face of affine dimension one below the ambient dimension.
  The imported `kefalopodaPolytope` is Definition 13, including the
  separate upper-coordinate bounds for $n\geq3$.
- `literallyWeak` implements Definition 14, v1 Eqs. (61)–(63) and journal
  Eqs. (62)–(64). The probability box is intersected with the lifts for
  every graph facet and every independent choice of signs. The lifted
  left-hand side is $\sum_e\phi_e w_e(p^0_e-p^1_e)$.
- `claim` asserts set equality for every $n\geq2$. The result negates
  precisely that proposition.

## Falsifier

With two parties, fix party zero first. Use $p^0_{01}=1$ and
$p^1_{01}=p^0_{10}=p^1_{10}=0$. It is causal by Eq. (37).
The graph lower bound $-y_{01}\leq0$ has a tight line segment from zero
to the unit vector on $(1,0)$. Taking the sign $-1$ on $(0,1)$
in the lift gives $1\leq0$.

## Evidence

The settling declaration is
`D5.S0.FiniteGeometry.Polytopes.BaumelerTselentisWolfCorrelationLift.result`.

## Triage

The same lower-facet mechanism applies for every party count $n\geq2$.
The opposite signs on a lower facet force $p^0_e=p^1_e$. A unit table
on any outgoing arc from the first party can violate that condition.

The adjoining prose describes the signed kefalopoda constraints. Under
that reading the largest signed sum for each fixed-point-free choice of
senders is the sum of absolute input differences on the chosen arcs. The
criterion in arXiv v1 Lemma 3 and journal Lemma 4 uses nonnegative normals
in the argument for this direction. The literal lower facets violate the
conclusion of that criterion even for the two-party graph triangle.

## ASSUMED-UNVERIFIED

The literature search in #39883 does not establish priority beyond the sources it checked.
