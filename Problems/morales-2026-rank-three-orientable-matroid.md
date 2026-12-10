---
slug: morales-2026-rank-three-orientable-matroid
bibkey: morales2026orientablematroids
doi: 10.48550/arXiv.2612.14131
url: https://arxiv.org/abs/2612.14131v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103
---

# Morales Question 5.1 in rank three

## Problem

Santiago Morales, *Orientable matroids representable only in characteristic p*, arXiv:2612.14131v1, Section 5, asks in Question 5.1, “Is there such a matroid of rank 3?” Here “such a matroid” refers to an orientable matroid representable over a finite field and over no characteristic-zero field. The construction is associated with [#42774](https://github.com/the-omega-institute/trureturing/issues/42774) and the [source note](../Library/Algebra/morales2026orientablematroids.md).

| Source condition | Lean counterpart |
| --- | --- |
| Finite ground, rank 3 | `M : Matroid (Fin 19)`, `M.E = Set.univ`, `M.eRank = 3` |
| Nonzero sign function with values in the three-element sign set | `IsRankThreeChirotope.range_signs`, `nonzero` |
| Alternation | `swap_first`, `swap_last` |
| Bases are exactly nonzero support | `support` on every ordered tuple, and rank three ensures every basis can be ordered as an injective triple |
| Three-term Grassmann–Plücker axiom | `grassmann_plucker` with `GPValues` for all five indices |
| Finite-field representation | `Represents (K := ZMod 103) M w` for columns in `Fin 3 → ZMod 103` |
| No characteristic-zero representation | Every representing family in any ambient module over any field forces `ringChar K = 103` |

## Motivation

An affirmative rank-three answer gives a finite-field representable orientable matroid whose characteristic set excludes zero even in rank three.

## Gap

The rank-three question is explicit in Morales v1. Kahn's characteristic-set theorem (1982) realizes finite prime characteristic sets, while Brylawski's planar-configuration work (1982) addresses rank-three characteristic constraints. Orientability of the same matroid is essential. Morales reports Campbell's orientable example, which is representable over the complex numbers. [Morales §1](https://arxiv.org/html/2612.14131v1#S1) · [Question 5.1](https://arxiv.org/html/2612.14131v1#S5.Thmtheorem1)

The abstract of Hiraishi and Moriyama (2018) reports infinitely many orientable rank-three matroids that are unrepresentable over a fixed characteristic-zero field. Taking that field to be the complex numbers excludes all characteristic-zero representations of those matroids, since the finitely many coordinates of any such representation generate a field that embeds in the complex numbers. Finite-field representability of those same examples remains unverified here. [Hiraishi and Moriyama, *Excluded Minors of Rank 3 for Orientability and Representability*](https://doi.org/10.1587/transfun.e101.a.1355)

## Route

The first four integer points form a projective frame. The fifteen intersection constraints and the nonzero last column force the other columns up to nonzero scale. The additional dependence of columns 13, 15 and 18 forces their prescribed integer determinant, 103, to vanish in every representing field. The prime-field columns give the reference matroid.

Set the sign of every permutation of the exceptional triple to zero and take the integer determinant sign on every other triple. The finite support check and alternating identities prove support equality. The determinant Grassmann–Plücker identity treats unaffected relations. In an affected relation, arrange the exceptional triple in the first factor. If either remaining index belongs to it, all products vanish. Otherwise three pivot sign tests give opposite strict signs for the two surviving terms. Both proofs use the same integer columns and their reduction over ZMod 103, so they concern the same matroid.

## Falsifier

A representation of the exhibited matroid over a field of characteristic other than 103 would contradict the characteristic obstruction. A failure of any chirotope clause on this matroid would invalidate the orientation construction.

## Evidence

The existence theorem is `MoralesRankThree.exists_rank_three_orientable_only_char_103`. Its proof uses `MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence` for the characteristic obstruction. The Scribe source attaches the resolution claim to the existence theorem. [Coordinate obstruction](../D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.lean) · [Sign construction and existence theorem](../D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.lean) · [Scribe source](../Blueprint/D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.scribe.cs)

The Reg audit is unfinished for the public theorems in both modules. The missing evidence includes enrolled determinant and sign observations, a source realization preserving the field and ambient module, and current bindings to the compiled declarations. [Audit issue #42837](https://github.com/the-omega-institute/trureturing/issues/42837)

## Triage

### What the settlement shows

- A positive rank-three answer is proved by the existence theorem.
- A field of characteristic 103 represents the same orientable nineteen-element matroid, and the characteristic obstruction excludes every other characteristic.
- Nineteen is an upper bound for the rank-three ground size. Its optimality and the unrestricted minimum in the first sentence of Question 5.1 remain open.

## ASSUMED-UNVERIFIED

The bounded literature search found no matching prior settlement in the material inspected. J-STAGE provides the 2018 abstract and limits full-text access to members or pay-per-view. An author bibliography records Hiraishi and Moriyama’s 2013 conference paper, *Orientable excluded minors of rank 3 for realizable matroids*. The search inspected its bibliographic record and did not obtain the paper. Finite-field representability of the examples in those works, prior settlement, and priority remain unverified. [J-STAGE abstract and access information](https://www.jstage.jst.go.jp/article/transfun/E101.A/9/E101.A_1355/_article) · [Literature scope and acceptance criteria](https://github.com/the-omega-institute/trureturing/issues/42774)
