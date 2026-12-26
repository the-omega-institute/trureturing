---
bibkey: murata1989petrinets
authors: Tadao Murata
year: 1989
title: "Petri nets: Properties, analysis and applications"
doi: 10.1109/5.24143
claim: "Equation (5): a marking reached by a firing sequence equals the initial marking plus the transposed incidence matrix applied to the vector that counts how often each transition fires."
strata_touched:
  - D5/S0/Computability/GuardedRules/FiringSequences
license: citation-only
triage: anchor
---

# The state equation and persistence of Petri nets

Section V-B defines the incidence matrix of a net with finitely many transitions
and places, writes one firing as a matrix equation, and sums these equations
along a firing sequence. The result is equation (5) on page 552. It says that the
marking after a firing sequence depends only on the firing count vector.

Section IV-F on page 548 calls a net persistent if, for any two enabled
transitions, the firing of one does not disable the other.

The matrix equations of the source assume a pure net, in which no place is both
an input and an output of one transition, and a net with a self-loop is first
made pure. The identity for the marking is the same without this assumption,
because each firing adds the output weights and subtracts the input weights.

The source is cited for the state equation and for the notion of persistence. It
is not cited for a criterion that decides, for all initial markings at once, when
the firing counts of the single transitions determine the firing sequences.

## Verified locator

- DOI: https://doi.org/10.1109/5.24143
- *Proceedings of the IEEE* 77 (4), 1989, pp. 541–580; Section IV-F, p. 548;
  Section V-B, equation (5), pp. 551–552.
