---
slug: song-2026-cayley-1221
bibkey: song2026cayley
doi: 10.48550/arXiv.2612.04388
url: https://arxiv.org/abs/2612.04388v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.avoidanceEGF_eq_paperEGF
  - D5/S3/Combinatorics/Permutation/Cayley/Song1212.result
---

# The 1221 component of Song's Problem 10.2

## Problem

> Determine Cay(1122), Cay(1221) and Cay(1212).

The registered component is Cay(1221). For any finite chain of positions, an exact-rank-$k$ word uses every letter of the initial alphabet of size $k$. It avoids 1221 when no four strictly increasing positions carry $a,b,b,a$ with $a<b$. The empty word is the unique rank-zero word. The registered goal gives a natural minimum-deletion decomposition and an explicit recursive series for all lengths and exact ranks. [Song, arXiv v1, Problem 10.2](https://arxiv.org/html/2612.04388v1#S10.Thmtheorem2) · [Preregistration and acceptance criteria](https://github.com/the-omega-institute/trureturing/issues/40738)

## Motivation

By Song's Lemma 2.5 the EGF determines a linear-order species up to isomorphism. A natural decomposition also specifies how to reconstruct the individual structures. The frozen 1122 series and the frozen 1212 primitive decomposition and derivative run expansion address the other two components. Song's equation (25) passes from the primitive 1212 class to its general class. [Lemma 2.5](https://arxiv.org/html/2612.04388v1#S2.Thmtheorem5) · [Equation (25)](https://arxiv.org/html/2612.04388v1#S10.E25) · [1122 result](../D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.lean) · [1212 result](../D5/S3/Combinatorics/Permutation/Cayley/Song1212.lean)

## Gap

Fixed-alphabet automata give counts allowing unused letters. Support-size inversion recovers the exact-rank coefficients. The literature and repository search recorded in the preregistration found no equivalent natural minimum-deletion decomposition with the prefix-profile transition. [Fixed-alphabet automata](https://arxiv.org/abs/math/0309269) · [Support-size transform, Lemma 8.2](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p267.pdf#page=28) · [Fixed-alphabet tables](https://math.haifa.ac.il/toufik/enumerative/tablewords456.html) · [Search scope](https://github.com/the-omega-institute/trureturing/issues/40738)

## Route

At positive exact rank, delete the whole minimum fiber and lower all remaining ranks by one. Record its positions as a nonempty mask. The inverse reinserts the minimum at the marked positions and raises the old ranks by one. A forbidden occurrence either comes entirely from old letters or has two inserted minima surrounding an old equal pair. Thus the reduced word must avoid 1221 and the old factor between the first and last occupied gaps must have distinct letters. Increasing bijections of the position chains commute with this decomposition.

For an old word $v$, let $B_v(t)$ be the largest one-based left endpoint of an equal pair before cut $t$, with value zero when the prefix has no equal pair. For extreme occupied gaps $i,j$, the mask is admissible exactly when $B_v(j)\le i$. If $h$ minima precede an actual output cut $t$, relocate the old value at $t-h$ and take the maximum with the one-based position of the penultimate minimum in that prefix. The relocation fixes zero and the minimum contribution is zero when fewer than two minima precede the cut.

For each output profile, group admissible masks by positive size and parent profile. The recurrence sums the product of each parent weight and the number of masks yielding the required output profile. The unique zero-length, zero-rank profile has weight one. Every positive-length, zero-rank profile has weight zero. Induction on rank gives the exact counts at every profile.

## Falsifier

A mask and a reduced word for which the reconstructed word fails the stated avoidance test would disprove admissibility or its converse. An output cut that disagrees with direct inspection of equal pairs would disprove the profile transition. A length and rank for which surjective-word enumeration disagrees with the factorial-normalized coefficient would disprove the series identity. A prior equivalent natural decomposition would invalidate the bounded originality claim.

## Evidence

The resolution endpoint `Song1221.result` proves the natural transport square for minimum deletion, the legality criterion and bounded prefix update, the recurrence by profile and exact rank, equality of the recursive weights with the profile-fiber counts, and both factorial-normalized EGF coefficient identities. The recurrence uses the same deletion equivalence as the structural result. The ranked series has zero coefficients for rank above length, and evaluating its rank variable at one gives the ordinary avoidance series. [Lean source](../D5/S3/Combinatorics/Permutation/Cayley/Song1221.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Permutation/Cayley/Song1221.md) · [Thirteen existing §3.9 gaps](https://github.com/the-omega-institute/trureturing/issues/40738#issuecomment-7455951001) · [Integrated theorem gap](https://github.com/the-omega-institute/trureturing/issues/40738#issuecomment-7456810928)


## Triage

The theorem-level determination covers the preregistered Cay(1221) component for arbitrary finite chains and every length and exact rank. It supplies the natural inverse and a recursive formal EGF. The closed scalar expression question is outside the registered scope. The other two patterns have separate results.

## ASSUMED-UNVERIFIED

Completeness of the literature search and discovery priority beyond the checked sources are unverified.
