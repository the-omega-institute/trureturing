---
slug: stirling-lucky-car-count
bibkey: colmenarejo2024lucky
doi: 10.48550/arXiv.2403.03280
url: https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Parking/StirlingLuckyCount.result
---

# Counting Stirling permutations by lucky cars

## Problem

Colmenarejo, Dawkins, Elder, Harris, Harry, Kara, Smith and Tenner ask in
Problem 49 of *Journal of Integer Sequences* 27 (2024), Article 24.6.7,
for the number of words $w\in Q_n$ whose displacement composition has $k$ zero
parts for each $k$ with $2\le k\le n-1$. The equivalent
[Problem 4 in arXiv v1](https://arxiv.org/html/2403.03280v1#Thmproblem4)
asks how many words in $Q_n$ have exactly $k$ lucky cars. Each label from 1 to n
occurs twice, and the entries between its copies are larger than it. A car
parks at the first vacant spot at or above its preference and is lucky if
that spot is its preference.

## Exact count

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

## Evidence

The recurrence is proved in Lean for all n and k using the same parking
semantics as `StirlingLuckyDisplacementSpectrum`. For example, the order-4
distribution from one through four lucky cars is `(6, 36, 49, 14)`. Direct
parking and independent word enumeration agree with the recurrence at
every state through order 7. The factorial and Catalan endpoint counts
and the total double factorial agree through order 10.

The earlier repository result for Problem 48 establishes that the
intermediate fibres are nonempty. The count recurrence answers the
separate question of their sizes. The source supplies the two endpoint
formulas. A bounded arXiv and Lean4Human search did not find a prior
answer for all the intermediate fibres. [Preregistration and proof record](https://github.com/the-omega-institute/trureturing/issues/47988)
