---
bibkey: kataiurbanwaldhauser2022matrices
authors: Kamilla Kátai-Urbán, Tamás Waldhauser
year: 2022
title: Multiplication of matrices over lattices
doi: null
url: https://arxiv.org/abs/2001.04656v1
claim: "Proposition 5.2 of the journal text, Proposition 2.2 of arXiv:2001.04656v1: a binary operation with an identity element is either associative, with associative spectrum constant 1, or antiassociative, with the Catalan numbers as its associative spectrum."
strata_touched:
  - D5/S3/Combinatorics/OrderedTrees/BracketingSeparation
license: citation-only
triage: anchor
---

# Bracketings over an operation with an identity

Kamilla Kátai-Urbán and Tamás Waldhauser, *Multiplication of matrices over lattices*,
Journal of Multiple-Valued Logic and Soft Computing 39 (2022), no. 1, 111–134.
[Zbl 1568.06006](https://zbmath.org/1568.06006)

## Verified locator

The proposition is number 5.2 in the [author copy of the journal text](http://www.math.u-szeged.hu/~twaldha/cikkek/2022_2.pdf)
and number 2.2 in the [preprint](https://arxiv.org/abs/2001.04656v1). Both copies contain the
statement with its full proof. The journal text adds that E. Lehtonen proved it independently.

The associative spectrum of an operation is the sequence whose nth term is the number of
different functions of n variables defined by the bracketings of n factors.

## Proof in the source

Let (ab)c ≠ a(bc). The proof is by induction on the number n of factors. If the outermost
multiplications of two different bracketings split the factors at the same place, the two left
parts or the two right parts differ. The induction hypothesis separates them, and the value 1 is
assigned to the other part. If the left parts have k and ℓ factors with k < ℓ, the values a, b, c
are assigned to the variables with numbers 1, k + 1, ℓ + 1 and the value 1 to all others. The
first bracketing gives a(bc) and the second gives (ab)c.

## Formal scope

The Lean module follows this induction. The paper states the count, which is the second Lean
theorem for each number of factors m ≥ 1. The first Lean theorem is read off from the proof. The
three positions, and which of the two bracketings gives (ab)c, depend only on the bracketings and
serve every operation with an identity. In the case of equal cuts the paper takes the separating
values from the induction hypothesis and does not name the positions.
