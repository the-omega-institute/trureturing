---
slug: hughes-insertion-degree-no-gap
bibkey: hughes2026a27755
doi: null
url: https://arxiv.org/abs/2608.27755v1
triage: theorem
motivation_gids:
  - D5/S1/Words/HughesUnaryInsertion.inserted_spectrum
---

# A gap in the minimum insertion degrees of finite languages

## Problem

Hughes's [Conjecture 1, §11](https://arxiv.org/pdf/2608.27755v2#page=8)
asks whether attaining degree $r$ forces every positive degree up to $r$
to occur. Write $I_k$ for insertion of a source split into $k$ successive
pieces into a host split into $k+1$ pieces. Empty pieces are allowed.
Degree means the least positive $k$ over all source pairs and all such splits.
The conjecture is the sole target here. The same counterexample also answers
Problem 1, which asks whether a gap can arise for finite languages even if
all individual pairs have gapless spectra.

## Motivation

For source $aaa$ and host $a^x b a^y b a^z$, the singleton spectrum
is $\{1,2,3\}$ by `D5/S1/Words/HughesUnaryInsertion.inserted_spectrum`.
The minimum for an output counts the gaps that gained letters. A change of
host can reduce that count.

## Gap

The minimum over hosts can remove every witness for a given degree.
The [iteration-depth theorem](hughes-iteration-depth-no-gap.md) concerns
the number of applications of an operation at fixed degree. Here the
operation is applied once and the number of inserted pieces varies.

## Route

Identify each host with its triple $(x,y,z)$. Keep the triples of sum 15
having a coordinate greater than 6, and also keep $(5,5,5)$. Every output
has sum 18. The center $(6,6,6)$ can only use the balanced host and gains
one letter in every gap.

Every other output has a coordinate greater than 6. If it is at least 10,
subtract 3 there. Otherwise the other coordinates sum to at least 9, so
one of them can lose 3. Both choices leave a retained host and exhibit a
single insertion. For example, $(7,6,5)$ gains letters in two gaps from
$(5,5,5)$ and in only one from $(7,3,5)$.

## Falsifier

The center lies in $I_3$ and outside $I_2$, while $I_1=I_2$. Thus degree
three occurs and degree two is absent. An alternative two-piece split of
the center would need a host bounded coordinatewise by the center. Only
$(5,5,5)$ qualifies, and two source pieces cannot occupy three gaps.

## Evidence

The [Lean result](../D5/S1/Words/HughesDegreeErasure.lean) negates a
necessary consequence of the conjecture for finite binary hosts and
source $aaa$. The proof translates between the literal factors of
`IterationDepthNoGap.fixedDegreeInsertion` and ordered masks in both
directions. Empty factor pairs pad a split to the required length. Each
source piece starts at most one new source run.

[Source note](../Library/Words/hughes2026a27755.md) ·
[Construction](https://github.com/the-omega-institute/trureturing-research/issues/431) ·
[Formalization target](https://github.com/the-omega-institute/trureturing/issues/47386)

## Triage

### What the settlement shows

- **Refutation.** `D5/S1/Words/HughesDegreeErasure.result` refutes
  Conjecture 1 and answers Problem 1 affirmatively. Overlapping shuffle
  sets erase degree two. Even for finite languages, equality of the first
  two stages alone cannot certify stabilization.
- **Surviving cases.** Theorem 9 still gives the singleton spectra here.
  Proposition 1 retains its initial-interval hypothesis. The two hosts
  producing $(7,6,5)$ violate the separability hypothesis of Proposition 2.
- **Scope.** Conjecture 2 for two singleton languages remains separate.
  The finite premise of Problem 2 fails. The more general multiplicity
  constructions in Research remain outside this theorem.

## ASSUMED-UNVERIFIED

Searches of the repository and pinned libraries give no priority claim.
The general constructions in Research are not certified by this counterexample.
