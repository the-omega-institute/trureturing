---
slug: gao-kitaev-li-li-2026-separable-mesh-distributions
bibkey: gaokitaevlili2026separablemesh
doi: 10.48550/arXiv.2610.08865
url: https://arxiv.org/abs/2610.08865v1
triage: theorem
motivation_gids:
  - D5/S1/Words/Patterns/Separable/MinimumCutKernel.minimum_cut_cartesian_kernel
---

# Coefficient recurrences for separable mesh distributions

## Problem

Gao, Kitaev, Li and Li, arXiv:2610.08865v1, §5.

> Enumerating the remaining 14 classes – those missing references in Tables 3–6 – remains an open problem, providing a natural direction for future work.

The distribution counts all positive-size permutations avoiding 2413 and
3142, indexed by length and number of occurrences. Below, `ab` represents
the cell `(a,b)`, with position before value. The increasing panel of the
first entry represents each frame. Reversal, complementation and inversion
transport occurrences and preserve the host class, since they preserve the
pair of forbidden patterns as a set. [Source tables](https://arxiv.org/html/2610.08865v1#S3.T3)
· [Conclusion](https://arxiv.org/html/2610.08865v1#S5)
· [Pinned TeX](https://arxiv.org/src/2610.08865v1)

| Table | Frame | Increasing mask |
| --- | --- | --- |
| 3 | S3 | 00, 02, 11, 20, 22 |
| 3 | S4 | 01, 10, 12, 21 |
| 3 | S6 | 00, 02, 20, 22 |
| 3 | S7 | 11 |
| 3 | S8 | ∅ |
| 4 | S15–S16 | 10, 12 |
| 5 | S81–S84 | 00, 11, 12, 20 |
| 5 | S85–S88 | 00, 11, 20 |
| 5 | S89–S92 | 00, 12, 20 |
| 5 | S93–S96 | 00, 20 |
| 5 | S97–S100 | 01, 10, 11, 21 |
| 5 | S101–S104 | 01, 10, 21 |
| 5 | S105–S108 | 10, 11 |
| 5 | S109–S112 | 10 |

## Motivation

The two variables mark size and occurrence count. An exact finite recurrence
for each coefficient determines the entire ordinary bivariate series.
The host has canonical least direct and skew cuts. Marks and occupied
cells retain the information that a cut needs to handle occurrences
crossing the two blocks.

## Gap

S105 has a published pointwise identity. A right endpoint contributes one
occurrence if it has an earlier smaller entry, by taking the last such entry.
Galehenbek et al., Theorem 3.1(iv), credit Gao, Kitaev, Li and Zhanseitov's
alternating-permutation preprint. If G(x,t) marks left-to-right minima on
positive-size separable permutations, Chen–Kitaev–Zhang Theorem 5 gives G
and the S105 series is G(xt,t⁻¹). The substitution is coefficientwise since
the number of records is at most size. The targeted literature search for the
other thirteen is described in the preregistration.
[Pointwise identity](https://arxiv.org/html/2612.02532v2#S3.Thmtheorem1)
· [Credited preprint](https://doi.org/10.2139/ssrn.7425138)
· [Record distribution](https://arxiv.org/html/2404.18517v1#Thmthm5)
· [Preregistration](https://github.com/the-omega-institute/trureturing/issues/39907)

## Route

For a set of at most two marks, its state gives the number of marks, their
induced order and the occupied cells of the unmarked points. Each unmarked point
has coordinates given by the numbers of marks to its left and below it.
The state set comprises one state for no marks on a nonempty host, 2⁴ for
one mark and 2·2⁹ for two marks, totalling 1041. The singleton vector has
one empty marking and one marking of size one with no occupied cells.

With i left marks and j right marks, the direct sum leaves the left cells
in place and shifts the right cells by (i,i). The skew sum shifts the left
cells by (0,j) and the right cells by (i,0). The joined support is their union.
The selected order follows the sign if both children provide one mark.
If one child provides both marks, retain its order. In either sign, a pair
of states is omitted when i+j exceeds two.

For length n>0, Vₙ consists of vectors with total masses 1, n and n(n−1)/2
in degrees zero, one and two. For each sign s, Tₛ convolves counts of child
markings over the state transition. Set D(n,z) to 1 exactly for the singleton
and its initial vector, and set H = D + H₊ + H₋. Then

```text
H_s(n,z) = sum over 0 < i < n and u in V_i and v in V_(n-i)
             [T_s(u,v) = z] (D(i,u) + H_(-s)(i,u)) H(n-i,v).
A_R(n,k) = sum over z in V_n of [L_R(z) = k] H(n,z).
```

The least cut of sign s has a singleton or opposite-sign left child and
an arbitrary nonempty separable right child. The readout L_R sums coordinates
with two increasing marks and occupied support disjoint from R. Thus each
A_R(n,k) counts the literal occurrence fiber, and A_R(0,k)=0.

## Falsifier

A failure of signed cell transport, of uniqueness of the least signed cut,
or a discrepancy between the state readout and a literal occurrence fiber
would invalidate the recurrence.

## Evidence

The Lean coefficient theorem covers every mask, all sizes and all counts,
including the separate zero-size convention. The source table specializes
it to the thirteen increasing masks. The unweighted series has zero
constant term, satisfies S²+(x−1)S+x=0, and is
S=(1−x−√(1−6x+x²))/2, with the square root of constant term one.
[Preregistration and registration disposition](https://github.com/the-omega-institute/trureturing/issues/39907)

## Triage

Candidate with an exact bivariate coefficient recurrence for thirteen
frames. The S105 calculation verifies the recurrence against literature.
The refinement records enough information to count crossing occurrences by
splitting the marked set, and the same proof covers any increasing length-two
mask on separable hosts. The source asks for enumerations in its conclusion.

## ASSUMED-UNVERIFIED

The journal text, the credited preprint's exact statement, and the authors'
view on recurrence-format enumeration have yet to be verified. A conventional
scalar formula for the remaining weighted series is a separate question.
