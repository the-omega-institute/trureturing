---
bibkey: cabreracasado2024hopf
authors: Yolanda Cabrera Casado; Maria Inez Cardoso Gonçalves; Daniel Gonçalves; Dolores Martín Barquero; Cándido Martín González; Iván Ruiz Campos
year: 2024
title: "Hopf Algebras and Associative Representations of Two-Dimensional Evolution Algebras"
doi: 10.1007/s00574-024-00433-4
url: https://arxiv.org/abs/2407.15769v2
claim: "Definition 3.2 names the tight universal p-algebra and defines faithfulness via the injectivity of its representing map. Theorem 3.10 excludes faithful associative commutative representations of A₃,α. Section 4 gives four-term representations in finite dimension."
strata_touched:
  - D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation
  - D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation
license: citation-only
triage: anchor
---

# Tight universal p-algebras and automorphism Hopf algebras

Section 2 defines the affine automorphism group scheme using algebra
automorphisms after extension of scalars to a commutative unital algebra.
Definition 3.1 and the discussion preceding Definition 3.2 give the two mixed
relations in both orders and the factorization property for the tight algebra.
The target of a tight representation is an associative commutative algebra
with an involution, with no unit required. Its factor maps are linear,
multiplicative, and commute with the involutions. The induced representing
map is faithful when it is injective.

Theorem 3.10 excludes faithful associative commutative representations of
`A₃,α`. The automorphism counterexample uses its characteristic-two
instance at α = 1 for the subalgebra with basis x, y and products
x² = x, y² = x + y, and xy = yx = 0. The Lean proof reestablishes this
instance using the ordered four-coefficient product.

Section 4 extends the representation identity to finite dimension with four
independent coefficients of the ordered monomials. Its mixed relations run
over ordered pairs of distinct basis indices. Proposition 4.1 identifies
perfect associative evolution algebras with coordinate algebras in its
faithful symmetric-image case. Proposition 4.5 assumes the equality of the
tight algebra with the automorphism Hopf algebra and derives consequences
according to whether the tight involution is trivial. The five-coordinate
character obstruction applies these source definitions.

## Verified locator

- DOI: https://doi.org/10.1007/s00574-024-00433-4
- URL: https://arxiv.org/abs/2407.15769v2
- Text: https://arxiv.org/html/2407.15769v2
- Locations: Section 2 for the automorphism group scheme, Definitions 3.1 and
  3.2 and the intervening universal property, [Theorem 3.10](https://arxiv.org/html/2407.15769v2#S3.Thmlemma10),
  Section 4 and Propositions 4.1 and 4.5.
