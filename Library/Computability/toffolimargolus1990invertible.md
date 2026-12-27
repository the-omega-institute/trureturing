---
bibkey: toffolimargolus1990invertible
authors: Tommaso Toffoli and Norman H. Margolus
year: 1990
title: "Invertible cellular automata: A review"
doi: 10.1016/0167-2789(90)90185-R
url: https://people.csail.mit.edu/nhm/ica.pdf
claim: "Section 5.4 constructs invertible automata from second-order rules in which the next state is a function of the present state minus the previous state. Footnote 2 calls a bijection φ of the states of an invertible system τ a time-reversal operator if the inverse of τ is φ⁻¹τφ."
strata_touched:
  - D5/S3/ObserverMemory/CellNetworks/Symmetries
  - D5/S3/ObserverMemory/CellNetworks/Reversal
license: citation-only
triage: anchor
---

# Second-order invertible automata

Section 5.4 (pp. 238–240) considers the relation $q^{t+1}=\tau q^t-q^{t-1}$
between three consecutive configurations. It is invertible for every map $\tau$,
because it can be solved for $q^{t-1}$, and it defines an ordinary automaton on
pairs of configurations, $(q^{t-1},q^t)\mapsto(q^t,\tau q^t-q^{t-1})$.

Footnote 2 (p. 231) calls a bijection $\varphi$ of the states of an invertible
system $\tau$ a time-reversal operator if $\tau^{-1}=\varphi^{-1}\tau\varphi$, where
$\varphi$ has regularity properties that depend on the context. It adds that a
system with such an operator is isomorphic to its inverse, which is stronger than
invertibility.

The source is cited for this construction and for this definition. The networks
that cite it add to each cell a private word that turns by itself and selects the
map $\tau$ at every tick. The source contains neither these networks nor their
symmetries, and it is not cited for the statements about public histories.

## Verified locator

- DOI: https://doi.org/10.1016/0167-2789(90)90185-R
- Author's copy read: https://people.csail.mit.edu/nhm/ica.pdf
- *Physica D* 45 (1990), 229–253, Section 5.4, equations (12), (13) and
  (17); footnote 2 on p. 231.
