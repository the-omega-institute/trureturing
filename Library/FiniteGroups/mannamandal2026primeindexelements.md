---
bibkey: mannamandal2026primeindexelements
authors: Pallabi Manna and Santanu Mandal
year: 2026
title: On the Prime Index Elements Graph of Finite Groups
doi: 10.48550/arXiv.2611.27642
url: https://arxiv.org/abs/2611.27642v1
claim: "Problem 7.10 asks in its second question whether (H1) implies (H2) for odd-order nilpotent K."
strata_touched:
  - D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation
license: citation-only
triage: anchor
---

# Manna and Mandal's Sylow conditions

## Verified locator

[DOI resolver](https://doi.org/10.48550/arXiv.2611.27642) · [arXiv v1 abstract](https://arxiv.org/abs/2611.27642v1)

Pallabi Manna and Santanu Mandal, *On the Prime Index Elements Graph of
Finite Groups*, arXiv:2611.27642v1. Section 2.1, printed page 3, imposes
finiteness throughout. Section 7.3, printed page 13 immediately before
Theorem 7.6, defines the conditions for a prime dividing the order of K.
Problem 7.10 is on printed page 15. Its second question asks whether
(H1) implies (H2), with the abelian Sylow case treated in the proof of
Corollary 7.8(iii). [Versioned PDF](https://arxiv.org/pdf/2611.27642v1)

For each such prime p let P be the Sylow p-subgroup of K and let
m_p = |K|/|P|. The root count N_p(P) counts subgroups of order p.
For each nontrivial cyclic C ≤ P the count c_P(C) includes every cyclic
D ≤ P in which C is a maximal subgroup. The inequalities are
N_p(P) ≤ 2m_p and c_P(C) ≤ 2φ(|C|)m_p − 1, respectively.
Nilpotence gives a unique Sylow subgroup at each prime. The Lean
definitions quantify over every Sylow subgroup and represent maximality
by the coatom predicate on C inside D. In a finite p-group this is
equivalent to relative index p.

The Lean refutation uses a six-dimensional algebra group of order 729
and a cyclic factor of order 23. The other two questions in Problem 7.10
concern joint sufficiency for a Hamiltonian cycle and the implication
from a Hamiltonian path to a cycle.
