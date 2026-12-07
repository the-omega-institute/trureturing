---
bibkey: mauhar2017hrepresentation
authors: Marie Mauhar, Joseph Rusinko, Zoe Vernon
year: 2017
title: H-Representation of the Kimura-3 Polytope for the m-Claw Tree
doi: 10.1137/15M1051890
url: https://arxiv.org/abs/1409.4130v2
claim: Theorem 4.5 identifies the Kimura-3 flow polytope on a claw tree with the intersection of the leaf-simplex constraints and the parity inequalities for the three nonzero characters.
strata_touched:
  - D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts
license: citation-only
triage: anchor
---

# The three-leaf Kimura-3 polytope and Pauli coupling cuts

## Verified locator

- Published article, SIAM Journal on Discrete Mathematics 31(2), 783–795 (2017). https://doi.org/10.1137/15M1051890
- Author preprint, version 2. https://arxiv.org/abs/1409.4130v2
- Definition 2.1 on p. 2, Definition 2.2 on p. 3, and Theorem 4.5 on p. 10 of the author preprint. [Preprint theorem](https://arxiv.org/pdf/1409.4130v2#page=10)

## Three-leaf specialization

At three leaves the deterministic zero-sum labels for the Klein four group are the triples (a, b, a + b). A probability law on these triples is a joint table on (a, b), with its three one-leaf laws given by the two marginals and the XOR law. For a nonzero character with kernel {0, k}, write s, t and u for the masses outside that kernel in the three leaf laws. The four odd-subset inequalities in Definition 2.2 become |s − t| ≤ u ≤ min(s + t, 2 − s − t). Theorem 4.5 gives the equivalence with feasible joint-table marginals. The repository formalizes this three-leaf statement by checking a finite elimination certificate.
