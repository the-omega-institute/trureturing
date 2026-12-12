---
slug: nagy-weiner-2026-projective-sidon-order-17
bibkey: nagyweiner2026extremalsecants
doi: 10.48550/arXiv.2610.28541
url: https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/ProjectiveSidon13.result
---

# Nagy and Weiner’s projective 2-Sidon problem at order 17

## Problem

Zoltán Lóránt Nagy and Zsuzsa Weiner state the question as Problem 6.4
in §6 of *Extremal secant size distributions in projective planes*.
[Problem 6.4, arXiv v1](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4)

> Determine the maximum size of a projective h-Sidon set.

This dossier fixes the affine case $q=17$ and $h=2$. For each subset $A$
of $\mathbb F_{17}$ and each projective coefficient class $[a:b:c]$
with $b^2-ac\ne0$, count the unordered pairs $\{u,v\}\subseteq A$ of
distinct elements satisfying $auv+b(u+v)+c=0$. The set qualifies when
every class gives at most two such pairs.

## Motivation

The condition bounds secant concurrence for the affine conic points
$[u:u^2:1]$ with $u\in A$. The line through the points for $u$ and $v$
contains $[-b:c:a]$ exactly when $auv+b(u+v)+c=0$. The condition
$b^2-ac\ne0$ puts $[-b:c:a]$ off the conic. The general maximum distance
separable (MDS) bound gives length at most $q+1$ for the corresponding
projective arcs over odd fields. The affine conic already has just $q$
points, and the additional secant condition gives the exact maximum
below. The frozen order-thirteen case gives maximum five for $h=2$.
[Shared source note](../Library/CharacterSums/nagyweiner2026extremalsecants.md)

## Gap

The order-seventeen target is a sharp upper bound and an attaining affine
set.
[Preregistration #43111](https://github.com/the-omega-institute/trureturing/issues/43111)

## Route

For the upper bound, the property passes to subsets. An affine substitution
$x\mapsto r+dx$ with $d\ne0$ changes the coefficients to
$(ad^2,(ar+b)d,ar^2+2br+c)$ and the discriminant to $d^2(b^2-ac)$.
The proof pulls back solution pairs of the image. Given distinct $x,y$ in
a seven-element subset, choose $d=(y-x)^{-1}$ and $r=-dx$ to send them
to $0,1$.

The upper-bound certificate checks all $\binom{15}{5}=3003$ choices of
five further residues. For each normalized seven-element set the checker
searches its six-element subsets and tries up to fifteen partitions of
each into three pairs. It proposes coefficients using the cross product
of the first two rows $(uv,u+v,1)$. A passing check verifies a nonzero
discriminant and three distinct unordered solution pairs with endpoints
in the set. Kernel evaluation proves success for each normalized set in
`certificate_valid`. The soundness lemmas turn those successes into
obstructions for all seven-element candidates.

For the lower bound, each admissible triple has a representative of the
form $(0,1,c)$ or $(1,b,c)$, obtained by dividing by its leading nonzero
coefficient. There are $17$ admissible triples in the first family and
$17^2-17$ in the second, since $c=b^2$ is excluded. The finite check
`witness_valid` verifies the pair bound on the proposed set over both
families. The soundness proof shows that the enumerated pairs cover every
unordered solution pair and that scaling preserves the count.

## Falsifier

A seven-element affine subset satisfying the pair bound for every
admissible coefficient class would contradict the upper bound. An
admissible triple giving three distinct solution pairs in the displayed
six-element set would contradict attainment.

## Evidence

The Lean carrier is `Finset (ZMod 17)`. Admissibility implies the triple
is nonzero. Nonzero scaling preserves admissibility and all solution
pairs, so the Lean quantification over triples gives the condition on
projective classes. Solutions are counted as two-element finsets.

The type of `D5.S3.Arith.FiniteFields.ProjectiveSidon17.result` is

```lean
({0, 1, 4, 8, 11, 16} : Finset (ZMod 17)).card = 6 ∧
  IsProjectiveTwoSidon ({0, 1, 4, 8, 11, 16} : Finset (ZMod 17)) ∧
  ∀ s : Finset (ZMod 17), IsProjectiveTwoSidon s → s.card ≤ 6
```

The finite checks use `decide +kernel`. The upper bound applies the generic
certificate soundness theorem `ProjectiveSidon.card_le_of_certificate` to
`certificate_valid`. The attaining set uses the generic witness soundness
theorem `ProjectiveSidon.checkGood_sound` with `witness_valid`.
[Lean source](../D5/S3/Arith/FiniteFields/ProjectiveSidon17.lean)

## Triage

- **Proved in Lean.** The affine maximum for $q=17$ and $h=2$ is six.
  The theorem gives a qualifying six-element subset and a universal upper
  bound of six. [Result](../D5/S3/Arith/FiniteFields/ProjectiveSidon17.lean)
- **Computed in Lean.** The normalized seven-element cases all have a
  checked obstruction, and the attaining set passes the pair check for
  every admissible normalized triple.

### What the settlement shows

Cardinality six alone is insufficient. In $\{0,1,2,3,4,5\}$ the three
pairs $\{0,5\}$, $\{1,4\}$, and $\{2,3\}$ all satisfy $u+v=5$.
The coefficient triple $(0,1,12)$ has discriminant $1$ and gives this
equation in $\mathbb F_{17}$. This example rules out a size-only
classification at six. The theorem settles the stated affine parameter
of Problem 6.4. Other parameter values and the version that allows the
point at infinity are outside its scope.

## ASSUMED-UNVERIFIED

The literature anchor is the arXiv v1 statement recorded in the shared
source note. Independent literature coverage and publication priority at
order seventeen are unverified.
