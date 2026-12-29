---
slug: stirling-lucky-car-count
bibkey: colmenarejo2024lucky
doi: 10.48550/arXiv.2403.03280
url: https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result
---

# Counting Stirling permutations by lucky cars

## Problem

Colmenarejo, Dawkins, Elder, Harris, Harry, Kara, Smith and Tenner, in *On the
lucky and displacement statistics of Stirling permutations*, ask in Problem 49
of *Journal of Integer Sequences* 27 (2024), Article 24.6.7, for the number of
words $w\in Q_n$ whose displacement composition has $k$ zero
parts for each $k$ with $2\le k\le n-1$. The equivalent
[Problem 4 in arXiv v1](https://arxiv.org/html/2403.03280v1#Thmproblem4)
asks how many words in $Q_n$ have exactly $k$ lucky cars. Each label from 1 to n
occurs twice, and the entries between its copies are larger than it. A car
parks at the first vacant spot at or above its preference and is lucky if
that spot is its preference.

## Motivation

The immutable Problem 48 theorem
`D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result`, already on
protected `dev`, shows that every intermediate fibre is nonempty.

## Gap

The source gives the two endpoint formulas.
[Problem 4 in arXiv:2403.03280v1](https://arxiv.org/html/2403.03280v1#Thmproblem4)
asks for the intermediate fibre sizes. The pinned DeepMind formalization
expressly covers §§1–5.
[DeepMind formalization scope](https://github.com/google-deepmind/formal-papers-2024/blob/8c34f76dd2f3b34eb1690de3e4c723a8941a48f1/arxiv/2403.03280/README.md#scope)
[Preregistration and proof record](https://github.com/the-omega-institute/trureturing/issues/47988)

## Route

Record an overflow bit for each arrival, equal to one if it parks above n.
Keep the number of words for each pair consisting of an overflow vector
and a lucky count. Initialize the empty state with multiplicity one.
For each state and each cut, insert two ones into the vector. Replace the
first one of the resulting vector by zero. Add one to the lucky count
exactly when that first one was inserted at the cut. Add the previous
state's multiplicity to this successor. The count for order n and lucky
count k is the sum over all order-n vectors with count k.

A word of order n+1 has one adjacent pair of the new largest letter.
Removing it identifies the smaller word and insertion cut uniquely. The
new cars do not change any parking decision for an old car at or below n.
Both old overflow cars and the new pair fill the spots above n in arrival
order. The first such car takes spot n+1. It is a new lucky car exactly
when it belongs to the inserted pair. This proves the transition and,
with the insertion bijection, the count recurrence.

## Falsifier

A word and insertion cut whose direct parking gives a different overflow
vector or lucky count would falsify the transition. An independently counted
fibre of a different size would falsify the recurrence.

## Evidence

The Lean theorem `D5/S3/Combinatorics/Parking/StirlingLuckyCount.result` proves
`luckyCount n k = recurrenceCount n k` for all natural n and k.

The original `exact_count.stdout` lists `(6, 36, 49, 14)` for `n=4`, from one
through four lucky cars. It records agreement between direct parking,
independent word enumeration, and the recurrence at every state through
`n=7`. The factorial and Catalan endpoint counts and the total double
factorial agree through `n=10`.
[Order-4 comparison](https://github.com/the-omega-institute/trureturing/issues/47988#issuecomment-8185194791)
[Checks through order 10](https://github.com/the-omega-institute/trureturing/issues/47988#issuecomment-8183006395)

## Triage

`theorem` for the exact Problem 49 count. Scope follows
[successor #47992](https://github.com/the-omega-institute/trureturing/issues/47992).

## ASSUMED-UNVERIFIED

Literature completeness and novelty are unverified.
