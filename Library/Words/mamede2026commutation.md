---
bibkey: mamede2026commutation
authors: Ricardo Mamede, Jose Luis Santos, Diogo Soares
year: 2026
title: Maximum number of one-element commutation classes of a permutation
doi: 10.48550/arXiv.2601.09395
claim: Theorem 3.9 bounds the number of one-element commutation classes by four, and Conjecture 5.1 excludes three.
strata_touched:
  - D5/S1/Words/Permutations/MamedeAdjacentWords
  - D5/S1/Words/Permutations/MamedeSourceAction
  - D5/S1/Words/Permutations/MamedeConditionalConverse
  - D5/S1/Words/Permutations/MamedeShapeExtraction
  - D5/S1/Words/Permutations/MamedeDeletionEquiv
  - D5/S1/Words/Permutations/Mamede/CommutationClasses
  - D5/S1/Words/Permutations/Mamede/ExcursionSpikes
  - D5/S1/Words/Permutations/Mamede/SingletonCount
license: citation-only
triage: anchor
---

# Maximum number of one-element commutation classes of a permutation

## Verified locator

DOI 10.48550/arXiv.2601.09395 identifies the preprint. The consulted source
is the original v1 PDF, SHA-256
`72492209e10add8d9ac97cdc0410d58da02a0ddb10983d384c919d0f86832a54`.
Section 2 identifies one-element classes with consecutive reduced words.
Section 3 establishes the four-element bound. Section 5 states the
conjectured set of counts. [arXiv:2601.09395v1](https://arxiv.org/pdf/2601.09395v1)

## Formal correspondence

The generators are the one-based swaps of positions `k` and `k+1`.
Appending a letter to the word right-multiplies the one-line permutation.
Every generator is self-inverse, so reversing a word gives the inverse
permutation and preserves the fibre up to equivalence. The commutation
quotient identifies shortest valid words by neighboring generator swaps
at index distance greater than one. The map `singletonClassEquiv` sends
each consecutive reduced word to its class and has exactly one preimage
for each singleton class. Reduced words form a finite fibre because their
length is fixed and their alphabet is finite. The identity has the empty
word as its unique reduced representative, and the consecutive-letter
condition is vacuous. At rank one, both permutations have one singleton
class under these definitions. The v1 Table 1 row instead reports one with
zero and one with one. Both counts are permitted by Conjecture 5.1.

## Deletion and uniqueness

Lemma 3.6 uses the excursion from `j` down to `m`, up to `M`, and down to
`i` in the first orientation. Proposition 3.7 proves uniqueness when
`j < i` by determining the outer words on disjoint intervals.
Proposition 3.8 constructs a deletion injection when `i ≤ j`. The
repository-derived `source_deletion_equiv` has a lift for every target
word. It therefore equates the actual fibres for `sigma` and
`sigma * gamma⁻¹`, where `gamma` represents the deleted excursion.
Each forward word is shorter by the same positive number of letters.

The proof of `singleton_commutation_class_count` derives the endpoint and
exterior conditions in the chosen orientation. It uses the disjoint
interval argument for `j < i`. For `i ≤ j`, the strict middle maximum of the
three segment lengths supplies the nonoscillating witness required by the
deletion theorem. Induction on reduced length transfers both the bound
and the exclusion of three.

## Exchanged extremes

When the permutation exchanges the extreme positions, every singleton word
has at least one eligible endpoint slot. A starting extreme determines
the entire word by stripping forced runs. Reversal gives the corresponding
uniqueness for a final extreme. Choosing one eligible slot for each word
gives an injection into the four slots. Exactly three singleton words force
two opposing extremes at the same end. For a final-end pair, reverse both
words and apply the starting-extreme argument to the inverse permutation.
Peeling the outer transposition and inducting on the remaining reduced words
therefore shows that the permutation is an involution in either case.
A reversal involution on three words fixes a
palindrome. In this case the palindrome and all other representatives
reduce to the outer transposition, with at most one word for each extreme
starter. This supplies the involution step independently of the published
involution classification cited in the preprint.
