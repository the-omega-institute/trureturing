---
slug: grytczuk-pawlik-pleszczynski-dihedral-shuffle-squares
bibkey: grytczuk2024variations
doi: 10.48550/arXiv.2308.13882
url: https://arxiv.org/abs/2308.13882v2
triage: theorem
motivation_gids:
  - D5/S1/Words/DihedralTernaryCounterexample.result
---

# An eight-letter counterexample to the dihedral shuffle-square conjecture

## Problem

Grytczuk, Pawlik and Pleszczyński ask whether every even ternary word admits a dihedral shuffle split. Conjecture 2 appears in §2.3, printed p. 7 of v2 and in §2.2, printed p. 5 of v1.

> Every even ternary word is a shuffle γ-square for a dihedral permutation γ.

A word is even when every letter occurs an even number of times. A split partitions all positions into two scattered subwords, each read in input order. The two subwords have a common length and are related in either direction by a rotation or reflection of their positions. [arXiv v2](https://arxiv.org/pdf/2308.13882v2) · [arXiv v1](https://arxiv.org/pdf/2308.13882v1)

| Source clause | Lean |
| --- | --- |
| Every finite ternary word with even letter multiplicities | `claim` quantifies over `List (Fin 3)` with `∀ a : Fin 3, Even (word.count a)` |
| Split into two ordered subwords of a common length | `IsDihedralShuffleSquare` filters the increasing position list by a Boolean assignment and its complement and checks both lengths |
| Dihedral permutation of the subword positions | `dihedralPosition` maps a zero-based index to a rotation or reflection residue |
| Either direction of similarity | The comparison in `IsDihedralShuffleSquare` is a disjunction of the two pointwise equalities |
| Refutation | `result : ¬ claim` |

## Motivation

Theorem 2 supplies a cyclic shuffle split for every even binary word. Conjecture 2 asks whether allowing both rotations and reflections suffices when the alphabet grows to three letters. [Primary text, §§2.1 and 2.3](https://arxiv.org/pdf/2308.13882v2)

## Gap

No earlier settlement was found in the arXiv and citation searches or in the related texts on ordinary shuffle squares, binary roots, ternary deletion and factor permutations surveyed in the preregistration. The authors' separate paper *More Variations on Shuffle Squares* studies permutations of contiguous factors in its own Conjecture 2. [Preregistration #39050](https://github.com/the-omega-institute/trureturing/issues/39050) · [More Variations on Shuffle Squares](https://doi.org/10.3390/sym15111982)

## Route

The word `00011022` has multiplicities four, two and two. A dihedral permutation preserves multiplicities, so a matching split would give each half two zeros, one one and one two. One half receives two of the first three zeros and reads `0012`. The other takes the remaining early zero and the zero after the two ones, giving `0102`. The zeros are cyclically adjacent in the first half and opposite in the second. Rotations and reflections of four positions preserve cyclic adjacency.

## Falsifier

The single even word `00011022` refutes the universal claim. The kernel proof uses the complementary partition to force half-length four. It exhausts the Boolean position assignments and checks both comparison directions for every element of the four-position dihedral group.

## Evidence

`DihedralTernaryCounterexample.result` is a proof of the negation of the full conjecture. [Lean](../D5/S1/Words/DihedralTernaryCounterexample.lean) · [Blueprint](../Blueprint/D5/S1/Words/DihedralTernaryCounterexample.md) · [Source note](../Library/Automata/grytczuk2024variations.md)

## Triage

- **Lean-verified.** Conjecture 2 is false.
- **Direct consequence.** Eight is the shortest possible counterexample length. For an even word of length at most six, assign half the occurrences of each letter to each subword. The resulting subwords have matching multiplicities. Every permutation on at most three positions is induced by a rotation or reflection, with the unique permutation for the empty set.
- **Open here.** Section 2.4 derives the ternary covering-family bound with constant two from Conjecture 2. That derivation loses its premise. Conjecture 3 allows general position permutation families and remains unresolved by this witness. [Primary text, §2.4](https://arxiv.org/pdf/2308.13882v2)

## ASSUMED-UNVERIFIED

Publication priority beyond the scoped literature search is unverified.
