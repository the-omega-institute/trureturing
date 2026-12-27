---
bibkey: perlesrabinshamir1963definite
authors: M. Perles and M. O. Rabin and E. Shamir
year: 1963
title: "The Theory of Definite Automata"
doi: 10.1109/PGEC.1963.263534
claim: "A definite automaton is one whose action depends only on the last k inputs for some fixed k; the paper relates the degree of definiteness to the least number of states."
strata_touched:
  - D5/S1/Dynamics/Symbolic/SkewProductOrbits
  - D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates
license: "Mathematical citation only; no copied prose or figures."
triage: anchor
---

# Definite automata

## Verified locator

- DOI: https://doi.org/10.1109/PGEC.1963.263534

M. Perles, M. O. Rabin and E. Shamir, *The Theory of Definite Automata*, IEEE
Transactions on Electronic Computers EC-12 (1963), no. 3, 233-243. The abstract
describes a definite automaton as one whose action depends only on the last `k`
inputs for some fixed integer `k`, and announces results on the least number of
states of an automaton of a given degree of definiteness.

An automaton with state set `A` and maps `g_c : A -> A` is definite when all
composites of `k` of these maps are constant.
`SkewProductOrbits.forall_subsingleton_orbits_iff` shows that `k = |A| - 1`
suffices as soon as every bi-infinite letter sequence carries at most one orbit,
and `NestedTowers/TowerCoordinates.exists_injOn_body_and_nonconstant` shows that
no smaller length suffices. The numbering of the corresponding statement in the
paper has not been checked, and no novelty is claimed for the bound.
