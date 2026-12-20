---
slug: ferreri-martinez-2026-arbitrary-lucky-set-pattern-count
bibkey: ferrerimartinez2026parkingpatterns
doi: 10.48550/arXiv.2611.07267
url: https://arxiv.org/abs/2611.07267v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Parking/DescentGapKernel
---

# Ferreri–Martinez's arbitrary lucky-set pattern count

## Problem

> That is, given an arbitrary lucky set \(I\) and a pattern \(\pi\), what is
> \(|O_n(I;\pi)|\)?

The objects are distinct parking outcome permutations. For any positive
\(n,m\), \(I\subseteq[n]\) a lucky set, and \(\pi\in S_m\), Definition 3.1
requires the first entry and all descent bottoms to belong to \(I\), and
excludes every classical occurrence of \(\pi\). [Question, §5,
p. 21](https://arxiv.org/html/2611.07267v1#S5.p2) ·
[Definition 3.1](https://arxiv.org/html/2611.07267v1#S3.Thmtheorem1)

## Motivation

The paper gives simplified formulas for selected length-three patterns
when \(I=[k]\). A recurrence allowing arbitrary lucky positions and
pattern length requires the full order of an occurrence across the
increasing blocks. The parking-word recurrence in
`D5/S3/Combinatorics/Parking/DescentGapKernel` tracks local descent and tie
weights for preference words. Here the object is the outcome permutation,
and the condition is classical subsequence avoidance.

## Gap

Harris and Martinez's Theorem 2.3 supplies the outcome characterization.
Ferreri, Harris, Martinez, and Swartz's Theorem 2.2 cuts the outcomes into
increasing blocks and obtains the unrestricted product
\(k!\prod_{a\notin I}|I\cap[a]|\), where \(k=|I|\).
Burstein's Theorems 1 and 3 give partial overlap at patterns \(132,213,231\)
after reversing the outcome. The descent tops of the reversed permutation
must lie in \(I\), and its final entry must lie in \(I\). The unique
permutations for descent matchings at \(231\) and \(312\) can be filtered
by that endpoint. For \(132\) on the reversed side, Burstein's map
\(\Psi\) to \(312\) preserves both the descent tops and the final entry,
so that filter transports as well. [Harris–Martinez](https://arxiv.org/pdf/2410.08057v2) ·
[Ferreri et al.](https://arxiv.org/pdf/2508.13917v2) ·
[Burstein](https://arxiv.org/pdf/2306.08065v6)

## Route

Label the increasing blocks \(1,\ldots,k\) in outcome order. In increasing
value order, record the block label of each value. The first occurrences
in this word are the values of \(I\). Conversely, sort the values
lexicographically by label and value. Each first occurrence starts its
block, which gives the two luck conditions and recovers the original
outcome.

Let \(F_\pi\) contain the length-\(m\) words \(z\) over \([k]\) such that
\((z_{\pi(j)},\pi(j))\) strictly increases with \(j\). An increasing list of
\(m\) values gives an occurrence precisely when the list of its block
labels lies in \(F_\pi\). The two forms order the same values by the same
keys.

At value \(a\), let \(S\) be the labels already used and \(F\) the set of
unmatched forbidden suffixes. Put \(A_a(S)=[k]\setminus S\) if \(a\in I\)
and \(A_a(S)=S\) otherwise. For \(x\in A_a(S)\), let \(T_x(F)\) delete
the first letter of each suffix starting with \(x\) and keep the other
suffixes. Then
\[
 R_a(S,F)=\sum_{x\in A_a(S)} R_{a+1}(S\cup\{x\},T_x(F)),
 \qquad R_{n+1}(S,F)=\mathbf1_{\{\varepsilon\notin F\}} .
\]
For each suffix, containment after reading \(x\) is equivalent to
containment of the greedily updated suffix in the remaining letters.
The continuation sets partition by the next label. Thus the answer is
\(R_1(\varnothing,F_\pi)\).

## Falsifier

A disagreement between a classical occurrence and the forbidden-subword
criterion would invalidate the transport. A discrepancy between a
state count and its valid continuations would invalidate the recurrence
even if a particular initial count agreed.

## Evidence

The public theorem `result` identifies the cardinality of
`AvoidingOutcomes I π` with the executable `outcomeCount I π`. The proof
composes the restricted permutation-to-word equivalence with the
continuation partition for all flags, seen sets and forbidden residuals.
The source uses zero-based indices, with \(a\) corresponding to \(a-1\)
in `Fin n`. [Lean source](../D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.lean) ·
[Source note](../Library/PermutationPatterns/ferrerimartinez2026parkingpatterns.md)

## Triage

Tier 1, a 2026 end-of-paper question. The arbitrary-set, arbitrary-length
recurrence is proved. An empty pattern gives zero avoiders. An empty outcome
avoids every nonempty pattern. A pattern longer than the permutation imposes
no avoidance restriction. For positive \(n\), omitting car 1 gives zero.

The proof shape is `content` and the admission basis is
`escape-witness`. The live witnesses are occurrence transport across
the block encoding and the disjoint continuation partition at arbitrary
states. The computational-content classification is `none`. The result
is a general counting identity with unbounded input sizes and the initial
finite set of forbidden words supplies one input to the recurrence. The
planning issue records the scope and the prior scratch registration.
[Planning issue #45824](https://github.com/the-omega-institute/trureturing/issues/45824)

## ASSUMED-UNVERIFIED

The arXiv record and related-source search, the cited primary papers and
the repository registry screen bound the priority assessment. They supply
no literature-wide priority result. Closed forms, asymptotics and improved
complexity bounds for special patterns are outside the proved recurrence.
