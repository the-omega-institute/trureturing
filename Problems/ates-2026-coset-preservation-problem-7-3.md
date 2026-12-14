---
slug: ates-2026-coset-preservation-problem-7-3
bibkey: ates2026cosetgenerators
doi: 10.48550/arXiv.2612.18299
url: https://arxiv.org/abs/2612.18299v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/CosetActions/FixedCosetBranching
---

# Ateş, Problem 7.3 — coset preservation

## Problem

> Is every family satisfying the conditions of Corollary 6.3 coset-preserving (Remark 6.5)? Equivalently, do these conditions imply (H1) of Theorem 6.6?

The paper uses one state $x_{Ha}$ for each right coset $Ha$ of $H\le G$. In the setting of Corollary 6.3 the output maps are admissible bijections, the subgroup has finite index $m\ge2$, and the corollary's two conditions are pairwise commutation and

$$
\theta_{x_{Ha}}(u)u^{-1}\in b^{-1}Hb
\quad\text{for all }a,u,b\in G\text{ with }Hb\ne Ha.
$$

Condition (H1) asks for $\theta_x(u)u^{-1}\in\operatorname{core}_G(H)$ for every state $x$ and input $u$. Lemma 4.2(a) expresses coset preservation as $\kappa(u)\in Hu$ for $\kappa=\theta_{x_H}$. [Problem 7.3](https://arxiv.org/pdf/2612.18299v1#page=33) · [Corollary 6.3](https://arxiv.org/pdf/2612.18299v1#page=29) · [Theorem 6.6](https://arxiv.org/pdf/2612.18299v1#page=31) · [Lemma 4.2](https://arxiv.org/pdf/2612.18299v1#page=8)

## Motivation

Remark 6.5 reports coset preservation in the families it checked. The existing fixed-coset branching theorem also relates fixed cosets to conjugacy into a subgroup, in its left-coset setting. [Remark 6.5](https://arxiv.org/pdf/2612.18299v1#page=30)

## Gap

The distinct-coset premise supplies every conjugate membership except the one indexed by the output's own state. The normal core requires that membership as well.

## Route

Fix $a,u$ and put $d=\theta_{x_{Ha}}(u)u^{-1}$. Representatives of the same right coset index the same conjugate of $H$. If $Had=Ha$, right-coset equality gives $ada^{-1}\in H$. If $Had\ne Ha$, take $b=ad$ in the premise to obtain $(ad)d(ad)^{-1}=ada^{-1}\in H$. Thus the missing conjugate also contains $d$, giving (H1). At $x_H$, the inclusion $\operatorname{core}_G(H)\le H$ gives $\kappa(u)u^{-1}\in H$, equivalently $\kappa(u)\in Hu$.

## Falsifier

A counterexample would supply a displacement $d$ passing all tests at $Hb\ne Ha$ while failing at $a$. Failure at $a$ forces $Had\ne Ha$, and the test at $b=ad$ then checks the same element $ada^{-1}$.

## Evidence

D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3 uses the quotient by Mathlib's right-coset relation for the states. Its conclusions are membership in Subgroup.normalCore at every state and input and membership in the actual right coset $Hu$ at the identity state. [Issue #44211](https://github.com/the-omega-institute/trureturing/issues/44211)

## Triage

The theorem takes the distinct-coset condition alone and applies to any group, subgroup and family of functions on the right-coset states. This covers the admissible, pairwise commuting families of Corollary 6.3.

## ASSUMED-UNVERIFIED

Priority beyond the pinned arXiv source and the searches recorded in the preregistration remains unverified. [Issue #44211](https://github.com/the-omega-institute/trureturing/issues/44211)
