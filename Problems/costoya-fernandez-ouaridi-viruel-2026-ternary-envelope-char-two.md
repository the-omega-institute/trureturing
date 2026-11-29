---
slug: costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-char-two
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/abs/2609.32784v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction
---

# Sharp ternary evolution envelopes in characteristic two

## Problem

For every field $K$ of characteristic two, find a three-dimensional
commutative $K$-algebra of evolution embedding dimension $3(3+1)/2=6$.
An evolution algebra has a basis with zero mixed products. An evolution
envelope is an injective multiplicative linear map into such an algebra
whose entire product span lies in the image. This is the $n=3$,
characteristic-two scope of the question. [CFV Definition 3.1](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem1) ·
[CFV Question 3.7](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7) ·
[Survey Question 42](https://arxiv.org/html/2610.22248v1#Thmquestion42)

## Motivation

The diagonal and unordered-pair construction gives the general upper bound
$n(n+1)/2$. Over $\mathbb F_2$, the field algebra $\mathbb F_8$ already
attains six via the published finite-field symmetric bilinear rank bounds and
the symmetric multiplication decomposition correspondence.
[CFV Theorem 3.5](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5) ·
[Ballet, Pieltant, Rambaud and Sijsling](https://arxiv.org/abs/1601.00126v2) ·
[Binary dimension-three scope](https://github.com/the-omega-institute/trureturing/issues/35591)

## Gap

The dimension-six result follows from the published formula. In any basis
$B$ of a perfect alternating ternary algebra $A$, the three mixed products
span $A$ by bilinearity, commutativity and vanishing basis squares. Every
representation in Definition 3.3 expresses the mixed products in the span
of its output vectors, so at least three output vectors are necessary.
The unordered-pair construction in Remark 3.4 gives the matching upper
bound $\varepsilon_B(A)\leq 3$. Hence $\varepsilon(A)=3$, and Corollary 3.6
gives $\operatorname{edim}(A)=3+3=6$. The formalization supplies an
independent Frobenius proof that works over arbitrary characteristic-two
fields, including imperfect fields.
[CFV Definition 3.3 and Remark 3.4](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem3) ·
[CFV Corollary 3.6](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem6)

## Route

For a perfect alternating product, the coordinatewise squares of the three
embedding columns lie in the kernel of the map sending target basis vectors
to their squares. The columns have a left inverse, and applying Frobenius
entrywise preserves the left-inverse identity. The squares are therefore
independent. The full image of the source lies in the range of the same map,
since pair products span the source. Rank-nullity gives a lower bound of six
even for targets without the envelope condition. The diagonal and pair
coordinates of Theorem 3.5 give an actual six-dimensional envelope.

## Falsifier

A perfect alternating ternary product over a characteristic-two field with an
injective multiplicative linear map into an evolution algebra of dimension
at most five would falsify the lower bound. Failure of a natural basis, the
multiplicativity equations or the product-span containment in the specified
six-dimensional construction would falsify its claimed realization.

## Evidence

The source verifies the lower bound and the six-dimensional envelope and
gives a product on $K^3$ with mixed basis products
$e_0e_1=e_0$, $e_0e_2=e_1$, $e_1e_2=e_2$ and all element squares zero.
These three mixed products span $K^3$.
[Lean source](../D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope.lean) ·
[Statement and proof outline](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope.md)

## Triage

Formalized prior result for the dimension-three characteristic-two case of
CFV Question 3.7 and Survey Question 42.

## ASSUMED-UNVERIFIED

Publication priority for the independent Frobenius proof remains unverified.
Attainment in dimensions at least four lies outside this dossier's scope.
