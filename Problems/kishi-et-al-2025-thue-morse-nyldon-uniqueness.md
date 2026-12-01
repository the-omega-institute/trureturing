---
slug: kishi-et-al-2025-thue-morse-nyldon-uniqueness
bibkey: kishikainakashimainenagabannai2025nyldon
doi: 10.48550/arXiv.2507.23659
url: https://arxiv.org/html/2507.23659v2
triage: theorem
motivation_gids:
  - D5/S1/Words/Nyldon/InfiniteUniqueness
---

# Uniqueness of the infinite Thue–Morse Nyldon factorization

## Problem

Kishi, Kai, Nakashima, Inenaga and Bannai write in Section 1 of
*Nyldon Factorization of Thue-Morse Words and Fibonacci Words*, “Our result
gives a factorization in type-(1). However, we have not shown its uniqueness
yet.” Type (1) here means an infinite sequence of finite, nonempty Nyldon
factors in nondecreasing lexicographic order, with concatenation equal to
the one-sided infinite Thue–Morse word. [Introduction](https://arxiv.org/html/2507.23659v2#S1)

## Motivation

Theorem 3 supplies one explicit factor sequence. At-most-one requires
comparing arbitrary pairs of factorizations for the same infinite word,
including pairs whose factor boundaries diverge after a common prefix.

## Gap

Finite Nyldon factorization and the strict inequality for a proper Nyldon
suffix apply to finite words. Applying these facts to two infinite
factorizations requires control of residual factors at both streams'
original boundaries.

## Route

At a shared boundary with unequal heads, the shorter head is a proper prefix
of the longer. Delete it on both sides and refactor the longer head's
nonempty remainder. Deleting a complete head weakly increases its stream's
head. Refactoring the partial head strictly decreases the opposing head.
This forces the smaller head to descend strictly. Each residual stays
within its original factor. The offsets advance without skipping any later
original boundary. At the later boundaries of the stream with the initially
smaller head, the descending head must be shorter than that initial head.
The finite alphabet admits only finitely many words below this length bound.
The contradiction forces equality at shared boundaries and hence equality
of all factors.

## Falsifier

Two distinct type-(1) factorizations at the same offset of any infinite word
over a finite totally ordered alphabet would falsify the general theorem.
For the paper question the word is the Thue–Morse word and the offset is zero.

## Evidence

The Lean theorem `typeOne_unique` proves equality of the two functions
enumerating factors. The hypotheses `TypeOne w base f` and
`TypeOne w base g` encode Nyldon membership, adjacent lexicographic
nondecrease, and equality of every finite concatenation with the
corresponding prefix at the same arbitrary natural offset. The general
proof uses finite Nyldon factorization and the proper Nyldon suffix
inequality, both proved from the recursive predicate in the same module.
[Lean source](../D5/S1/Words/Nyldon/InfiniteUniqueness.lean) ·
[Charlier–Philibert–Stipulanti, Definition 4, Proposition 5 and Theorem 13](https://arxiv.org/pdf/1804.09735v2)

The literal Lean application uses `a = false`, `b = true`, offset zero and
the named binary digit-parity word `D5.S1.Words.Complexity.thueMorse`.
Its factor sequence starts with `a, b, ba, baabbaa`. At zero-based index
`n + 4` the next factor is `b · TM_(2*n+2) · complement(TM_(2*n+4)) ·
complement(dropLast(TM_(2*n+4)))`. A transient Lean application proves
`∃! f, TypeOne thueMorse 0 f` and pointwise equality to the explicit
sequence from the premise `TypeOne thueMorse 0 kishiFactors`.
The same check verifies that the paper's recursive finite blocks
\(\mathrm{TM}_0=a\) and
\(\mathrm{TM}_{k+1}=\mathrm{TM}_k\overline{\mathrm{TM}_k}\) equal the
length-\(2^k\) prefixes of the named Lean word, using its dyadic identity.
Theorem 3 supplies that premise in the paper, via Lemmas 5, 6 and 9.
[Definition 1](https://arxiv.org/html/2507.23659v2#Thmdefinition1) ·
[Theorem 3](https://arxiv.org/html/2507.23659v2#Thmtheorem3) ·
[Kishi et al. literature note](../Library/Automata/kishikainakashimainenagabannai2025nyldon.md)

## Triage

The general Lean theorem establishes at-most-one over finite ordered
alphabets. Together with the paper's existence theorem it gives exactly one
type-(1) factorization of the infinite Thue–Morse word. The scope is
infinite sequences of finite factors.

## ASSUMED-UNVERIFIED

The paper's existence proof remains a literature dependency of the concrete
conclusion. The Lean application takes its three properties as a premise.
Literature priority beyond the sources examined is unverified.
