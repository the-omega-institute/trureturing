---
bibkey: bondlevine2016abelian
authors: Benjamin Bond; Lionel Levine
year: 2016
title: "Abelian Networks I. Foundations and Examples"
doi: 10.1137/15m1030984
url: https://arxiv.org/abs/1309.3445
claim: "Lemma 4.4: from a given initial state and input, either an abelian network has no finite complete execution, or every legal execution is finite, a complete legal execution exists, and all complete legal executions process each letter equally often."
strata_touched:
  - D5/S0/Computability/GuardedRules/FiringSequences
license: citation-only
triage: anchor
---

# Executions of abelian networks

An abelian network consists of automata on a graph that satisfy two axioms, which
make the state of each automaton and the number of messages it sends independent
of the order of its input. An execution is a word of letters to be processed. It
is legal if every letter is present when its turn comes, and complete if no
letter is left at the end.

Lemma 4.3 is the least action principle: a legal execution processes no letter
more often than a complete one. Lemma 4.4 follows from it. Either no finite
execution is complete, or all legal executions are finite and the complete legal
ones have the same letter counts.

The source is cited for this pattern, in which the letter counts do not depend on
the order of execution. It is not cited for explicit letter counts of guarded
rules, for the number of complete executions, or for a converse that recovers
independence of the rules from the letter counts.

## Verified locator

- DOI: https://doi.org/10.1137/15m1030984
- Preprint: https://arxiv.org/abs/1309.3445, Lemmas 4.3 and 4.4.
- *SIAM Journal on Discrete Mathematics* 30 (2), 2016, pp. 856–874.
