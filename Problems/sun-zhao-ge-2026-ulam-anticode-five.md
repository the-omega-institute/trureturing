---
slug: sun-zhao-ge-2026-ulam-anticode-five
bibkey: sun2026ulam
doi: null
url: https://arxiv.org/abs/2612.40620v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.result
---

# Maximum five-letter Ulam anticodes outside the two lifted-ball containers

## Problem

The concluding remarks of Sun, Zhao and Ge, arXiv:2612.40620v1, give a
five-letter example for the Ulam anticode problem. Issue #47924 asks for the
maximum size in this finite case and for all maximizers up to a common
relabelling of symbols and optional simultaneous reversal of positions.
A family is admissible if every pair of its permutations shares an ordered
subsequence of length three and the family is contained in neither an ordered
three-symbol cylinder nor a radius-one Ulam ball. Here a cylinder consists of
all permutations containing the same fixed ordered triple.
[Published source, concluding remarks](https://arxiv.org/abs/2612.40620v1) · [Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)

## Motivation

The Ulam distance on five-letter permutations is five minus their longest
common subsequence length. A shared triple is therefore equivalent to
distance at most two, and a shared quadruple with a center is equivalent to
distance at most one. For the source's lifted-ball condition, the parameter
equation $|C|+2r=2$ gives a two-symbol deletion cylinder or a radius-one ball
on the full alphabet. Deleting two symbols leaves the ordered triple that
defines the cylinder.

## Gap

The source gives one admissible family of eighteen permutations, which
establishes a lower bound. The finite question also asks whether a larger
admissible family exists and which families attain the maximum.
[Published source, concluding remarks](https://arxiv.org/abs/2612.40620v1) · [Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)

## Route

Relabel a member of the family to the identity. Any cylinder containing the
family then comes from a triple in the identity word. Search the graph on
five-letter permutations whose edges join distinct words with a shared
triple. Inclusion and exclusion branches cover all possible completions of
the current clique. A size or coloring bound below eighteen rules out a
branch, and a cylinder cut requires the entire remaining support to be in a
single cylinder. A covered leaf restricts any qualifying completion to a
listed target of cardinality eighteen.
[Certificate soundness, `UlamAnticodeFiveCertificate.check_sound`](../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.lean#L139)

Lean's `Family` is a finite set of permutations of `Fin 5`. Its `Admissible`
predicate encodes the common-subsequence condition and both exclusions.
`SameOrbit` uses one relabelling and one reversal choice for the entire family.
The word binding connects the certificate vertices to these permutations.
Transporting the anchored targets back to families gives existence of a
representative orbit. The representative checks supply attainment and
separation under all allowed actions, which gives uniqueness of the index.

## Falsifier

An admissible family larger than eighteen falsifies the bound. A listed
representative of the wrong size or failing admissibility falsifies attainment.
A size-eighteen admissible family in zero or two distinct listed orbits
falsifies the classification.

## Evidence

The independent finite replay found 180 labelled maximizers. The three orbits
contain 40, 120 and 20 families in representative index order. The replay
counts distinct families and their images under the allowed actions.
[Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)

The registered host `make lean` build checked `UlamAnticodeFiveResult.result`
at `acabc7825aa314dc4e199940eacf6f5de47d72bd`, completing 721 jobs with exit
status 0. The scoped report gives the declaration statement ID
`sha256:49f24a3baeae1bc2fb54130d9031ea86f674f0a9b2c1b218e6dc970762f1eb74`
and axiom closure `Classical.choice`, `Quot.sound` and `propext`. Its type,
`UlamAnticodeFiveCertificate.Result`, gives an upper bound of eighteen,
admissibility and attainment for each of the three representatives, and a
unique representative index for every maximizer.

The bound and all three orbit clauses are rendered as authored in
`Blueprint/D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.md`.
The registered `make emit` command completed with exit status 0. The exact
verification is recorded in [issue comment 8170537441](https://github.com/the-omega-institute/trureturing/issues/47924#issuecomment-8170537441).
[Lean theorem](../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.lean#L22) · [Proposition definition](../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.lean#L265) · [Bibliography note](../Library/CayleyGrowth/sun2026ulam.md)

## Triage

`theorem`. Lean checked the exact maximum and classification for $n=5$ and
$d=2$. The Result module is frozen with module statement ID
`sha256:198c58e5d6f7a87747444f4cd72f809234dd00d33c0c80eb901b0396ac9dfaf4`.
[Frozen Result module record](../Golden/Frozen/state/D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.lean.json)

Reg acceptance and merge remain pending.

## ASSUMED-UNVERIFIED

The literature evidence covers the concluding remarks of arXiv:2612.40620v1
and the five-letter investigation recorded in #47924. Coverage of the broader
literature and historical priority remain undetermined.
[Published source](https://arxiv.org/abs/2612.40620v1) · [Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)
