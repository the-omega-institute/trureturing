---
slug: nagy-weiner-2026-projective-sidon-order-13
bibkey: nagyweiner2026extremalsecants
doi: 10.48550/arXiv.2610.28541
url: https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/ProjectiveSidon11.result
---

# Nagy and Weiner’s projective 2-Sidon problem at order 13

## Problem

Zoltán Lóránt Nagy and Zsuzsa Weiner state the question as Problem 6.4
in §6 of *Extremal secant size distributions in projective planes*.
[Problem 6.4, arXiv v1](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4)

> Determine the maximum size of a projective h-Sidon set.

This dossier fixes $q=13$ and $h=2$. For each subset $A$ of
$\mathbb F_{13}$ and each projective coefficient class $[a:b:c]$ with
$b^2-ac\ne 0$, count the unordered pairs $\{u,v\}\subseteq A$ of distinct
elements satisfying $auv+b(u+v)+c=0$. The set qualifies when every class
gives at most two such pairs.

## Motivation

The source obtains this incidence condition by restricting its point set
to affine points on a conic. The frozen order-eleven result gives maximum
six at $h=2$. The order-thirteen case asks for the same extremal quantity
over a different field. [Shared source note](../Library/CharacterSums/nagyweiner2026extremalsecants.md)

## Gap

The order-thirteen target is the maximum and its attainment. The result
answers it by classifying every subset of $\mathbb F_{13}$ by cardinality.
[#42986](https://github.com/the-omega-institute/trureturing/issues/42986)

## Route

For fixed admissible coefficients, every endpoint belongs to at most
one solution pair. The equation in its partner has the linear form
$(au+b)v+(bu+c)=0$. If both the coefficient of $v$ and the constant
term vanish, then $b^2-ac=b(au+b)-a(bu+c)=0$. Therefore $k$ solution
pairs use $2k$ distinct elements, and all sets of size at most five qualify.

The property passes to subsets. An affine substitution $x\mapsto r+dx$
with $d\ne0$ changes the coefficients to
$(ad^2,(ar+b)d,ar^2+2br+c)$, with discriminant $d^2(b^2-ac)$.
The proof pulls solution pairs of the image back to pairs for these
coefficients. Given distinct $x,y$ in a six-element set, choose
$d=(y-x)^{-1}$ and $r=-dx$ to send $x,y$ to $0,1$.

The order-thirteen `certificate_valid` uses kernel evaluation to check
that `rejects (0 :: 1 :: l)` is true for each of the $\binom{11}{4}=330$
four-element sublists `l` of the residues $2,\ldots,12$. Each resulting
list is its own sole six-element sublist. For that sublist, `rejects`
tries up to fifteen partitions into three pairs, using the cross product
of the first two rows $(uv,u+v,1)$ as a candidate coefficient triple.
A successful check verifies that the discriminant is nonzero, that each
pair has distinct endpoints in the list and satisfies the equation, and
that the three unordered pairs are distinct. The result applies the generic
`ProjectiveSidon.card_le_of_certificate` with `n = 4`, the proof that the
residue list contains exactly the field elements other than $0,1$, and
`certificate_valid`. If a qualifying set had size at least six, a
six-element subset would still qualify after normalizing two of its
elements to $0,1$. The checked `rejects` witness for that image gives
three solution pairs for one admissible triple, contradicting the pair
bound.

## Falsifier

A six-element subset that satisfies the pair bound for every admissible
coefficient class would contradict the upper bound. An admissible
triple giving three distinct solution pairs in any set of size at most
five would contradict the other direction of the classification. Such
a triple for $\{0,1,2,3,4\}$ would also contradict attainment there.

## Evidence

The Lean carrier is `Finset (ZMod 13)`. A triple with nonzero
discriminant is nonzero. Multiplying it by a nonzero scalar preserves
both admissibility and its solution pairs, so quantifying over
admissible triples is equivalent to quantifying over their projective
classes. The pair count uses two-element finsets, with no ordering of
the endpoints.

The result declaration is `D5.S3.Arith.FiniteFields.ProjectiveSidon13.result`.
Its full type is

```lean
({0, 1, 2, 3, 4} : Finset (ZMod 13)).card = 5 ∧
  ∀ s : Finset (ZMod 13), IsProjectiveTwoSidon s ↔ s.card ≤ 5
```

The first conjunct and the reverse implication give the attaining set.
The forward implication gives the upper bound. The scratch Lean check
reports `propext`, `Classical.choice`, and `Quot.sound` for this
declaration. [Lean source](../D5/S3/Arith/FiniteFields/ProjectiveSidon13.lean)

## Triage

- **Proved in the Lean proof.** For $q=13$ and $h=2$, the maximum is five
  and the qualifying subsets are exactly those of size at most five.
- **Computed in Lean.** Every six-element set containing $0$ and $1$
  has a checked admissible triple with at least three solution pairs.
- **Scope.** The endpoint argument explains the size-five guarantee.
  The upper bound uses the exhaustive check at order thirteen. Other
  parameter values and the all-field extremal question are outside this
  dossier.

## ASSUMED-UNVERIFIED

The checked literature scope is the supplied arXiv v1 problem and the
shared source note, which records the order-eleven result. Independent
literature coverage and publication priority at order thirteen are
unverified.
