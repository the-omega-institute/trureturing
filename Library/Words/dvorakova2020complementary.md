---
bibkey: dvorakova2020complementary
authors: Lubomíra Dvořáková, Kateřina Medková, and Edita Pelantová
year: 2020
title: "Complementary symmetric Rote sequences: the critical exponent and the recurrence function"
doi: 10.23638/DMTCS-22-1-20
url: https://arxiv.org/abs/2003.06916v3
claim: Observation 40 expresses the recurrence function of a uniformly recurrent sequence using the maximum return word length over its factors of a given length.
strata_touched:
  - D5/S1/Words/ReturnWords/CassaigneReturnGapBound.recurrenceFunction_eq
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.23638/DMTCS-22-1-20

Source: https://arxiv.org/abs/2003.06916v3

Discrete Mathematics & Theoretical Computer Science 22(1), article 20.
Section 1 defines a sequence over a finite alphabet and treats the empty
factor as occurring at every index. Section 8, Definition 39 and
Observation 40 on p. 24 of arXiv v3, give the least covering length and its
formula in terms of return words.

## Scope

A return word runs from one occurrence start up to the next, so its length
is the consecutive-start gap. The maximum over all factors of length n gives
the gap term in the formula. At length zero the empty factor occurs at every
start, its return words have length one, and a window of length zero covers
it. These values follow from the definitions. Cassaigne and Chekhova give
the positive-length identity with the same gap convention in Definition 2.1
and Lemma 2.2, printed p. 2255.
[Annales de l’Institut Fourier 56(7), 2249–2270](https://www.numdam.org/item/AIF_2006__56_7_2249_0.pdf#page=8)

The Lean statement uses an arbitrary ambient alphabet type. A covering
bound at length one puts every used letter in a fixed finite prefix, so
restricting to the used letters preserves all factor occurrences and gaps.
The statement takes the covering-length infimum in ENat.
