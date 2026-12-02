---
slug: szymik-vik-2025-power-quandle-question-3-4
bibkey: szymikvik2025powerquandles
doi: 10.2140/involve.2025.18.387
url: https://arxiv.org/pdf/2111.08998v2
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4
---

# Szymik–Vik Question 3.4 on finite power quandles

## Problem

Question 3.4 of Markus Szymik and Torstein Vik, *Groups, conjugation and
powers*, arXiv:2111.08998v2, PDF page 8, asks the following.

> Are there two non-isomorphic finite groups G and H that have isomorphic underlying power quandles?

Definition 1.1 and Example 1.2 require one bijection preserving the identity,
left conjugation and the powers for every integer exponent.
[Versioned source](https://arxiv.org/pdf/2111.08998v2#page=8)

## Motivation

Theorems 3.1 and 3.2 recover the central quotient and the center of a
finite group from its power quandle. Question 3.4 asks whether
the same operations determine its full multiplication up to isomorphism.

## Gap

The quotient construction at p = 3 comes from Jezernik–Moravec,
Theorem 2.13. An explicit bijection must select a central coordinate
that is invariant under conjugation and homogeneous under powering.
The two multiplications must also be distinguished by an invariant
of groups. [Quotient source](../Library/FiniteGroups/jezernikmoravec2015commutators.md)

## Route

Let k = 𝔽₃ and write v = (a,b,c,d), u = (A,B,C,D). The alternating
form β has coordinates `(aB−bA, bC−cB, bD−dB, cD−dC)`.
On k⁴ × k⁴, multiplication adds β to the sum of the central
coordinates. On k⁴ × k³ × k, it adds `qβ` to the middle sum, where
`q(z) = (z₁₂−z₃₄, z₂₃, z₂₄)`, and adds the last coordinate
independently. The zero tuple is the unit and negation is inversion.
Both carriers have 3⁸ = 6561 elements.

For fixed v, define the linear functional ℓᵥ on the four central
coordinates by the first applicable row.

| Condition | ℓᵥ(z) |
| --- | --- |
| b ≠ 0 | z₃₄ + (d/b)z₂₃ − (c/b)z₂₄ |
| c ≠ 0 | z₁₂ + (a/c)z₂₃ |
| d ≠ 0 | z₁₂ + (a/d)z₂₄ |
| b = c = d = 0 | z₃₄ |

The functional sends ω = (1,0,0,1) to 1, vanishes on β(v,u) for every u,
and is invariant under nonzero scaling of v. The bijection is
`(v,z) ↦ (v,qz,ℓᵥ(z))`. Its inverse at `(v,t,s)` is
`(v,r(t) + (s − ℓᵥ(r(t)))ω)`, where r inserts a zero fourth coordinate.
Left conjugation changes the second operand's central coordinates
by twice the alternating form, with the projection applied in the split
group. Integer powers scale the coordinates by the residue of the
exponent. The functional identities give preservation in both cases,
including the zero residue by linearity.

## Falsifier

Failure of either inverse equation, a preservation law for the common
bijection, or the obstruction to a multiplicative isomorphism would
invalidate the proposed answer.

## Evidence

The native declaration
`D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4`
quantifies over actual finite group structures and supplies both orders,
nonexistence of a multiplicative equivalence, and one equivalence
preserving the unit, left conjugation and all integer powers.

## Triage

### What the settlement shows

Question 3.4 has an affirmative answer at order 6561. In the first group,
commutation against the first two basis elements forces the base
coordinates of each central element to vanish. Each such element is a
product of four commutators. In the second group the last-coordinate
homomorphism kills every commutator and is nontrivial on the center.
This obstruction survives any multiplicative isomorphism. The coordinate
bijection respects the operations of the question despite that obstruction.

Question 5.6 concerns pq-generation. Theorem 5.5 in the source links
pq-generation and reconstruction from the power quandle. The native
declaration here addresses Question 3.4.

## ASSUMED-UNVERIFIED

First-answer and first-formalization priority and minimal witness order
remain unverified. The literature audit included the two Jezernik–Moravec
papers, Lebed's related work and Vik's Lean repository. OpenAlex citation
enumeration was rate-limited, and indexed public searches have incomplete
coverage. [Source and scope audit](https://github.com/the-omega-institute/trureturing/issues/37424)
