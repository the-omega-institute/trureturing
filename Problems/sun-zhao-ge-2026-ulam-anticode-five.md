---
slug: sun-zhao-ge-2026-ulam-anticode-five
bibkey: sun2026ulam
doi: null
url: https://arxiv.org/abs/2612.40620v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check_sound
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

The published example gives a lower bound of eighteen. The finite question
also needs a universal upper bound and a way to identify the orbit of every
family attaining it. Issue #47924 records the finite search and independent
replay for this five-letter case. [Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)

## Route

Relabel a member of the family to the identity. Any cylinder containing the
family then comes from a triple in the identity word. Search the graph on
five-letter permutations whose edges join distinct words with a shared
triple. Inclusion and exclusion branches cover all possible completions of
the current clique. A size or coloring bound below eighteen rules out a
branch, and a cylinder cut requires the entire remaining support to be in a
single cylinder. A covered leaf restricts any qualifying completion to a
listed target of cardinality eighteen.
[Certificate soundness theorem](../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.lean#L139)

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

The independent finite replay found 180 labelled maximizers. The three
representative orbits have sizes 40, 120 and 20 in representative index order.
These counts come from enumerating families and their images under the
allowed actions. [Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)

The Lean endpoint is `UlamAnticodeFiveResult.result` with statement
`UlamAnticodeFiveCertificate.Result`. The proposition gives the upper bound
of eighteen, admissibility and attainment for all three representatives,
and exactly one representative index for each maximizer. The labelled
total and orbit sizes are outside its statement. The four supporting modules
`UlamAnticodeFive`, `UlamAnticodeFiveCertificate`, `UlamAnticodeFiveClassification`
and `UlamAnticodeFiveOrbitAction` individually passed scoped Lean. The final
theorem is awaiting its build with the word binding and representative transport.
[Lean endpoint](../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.lean) · [Certificate statement](../D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.lean#L265)

## Triage

`theorem`. The finite instance has a replayed bound and orbit census. The
full Lean settlement is pending verification of the exact endpoint.

## ASSUMED-UNVERIFIED

The source scope is the concluding remarks of arXiv:2612.40620v1 and the
five-letter instance recorded in #47924. Coverage of the broader literature
and historical priority remain undetermined. The finite search addresses
five symbols at diameter at most two.
[Published source](https://arxiv.org/abs/2612.40620v1) · [Issue #47924](https://github.com/the-omega-institute/trureturing/issues/47924)
