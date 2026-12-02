---
slug: cfv-2026-minimal-evolution-envelope-f2
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/abs/2609.32784v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.evolution_embedding_iff_finiteRank
---

# Unique minimal evolution envelopes in dimension two over the two-element field

## Problem

Costoya, Fernández Ouaridi and Viruel ask in Question 5.8, “Which commutative
algebras have a unique, up to isomorphism, minimal evolution envelope?”
Survey Question 42 repeats this clause. The case here is every two-dimensional
vector space $A$ over $\mathbb F_2$ with a commutative bilinear product $\mu$.
An evolution envelope is a finite-dimensional space $E$ with a commutative
bilinear product $\nu$ and a Hamel basis with zero mixed products, together
with an injective multiplicative linear map $f:A\to E$ whose image contains
the span of all target products. A minimum envelope exists, and for any two
minimum envelopes $(E,\nu,f)$ and $(G,\xi,g)$ there is a multiplicative linear
equivalence $e:E\to G$ satisfying $e\circ f=g$. The minimum compares all
finite-dimensional envelopes. The source product need only be commutative
and bilinear. [Question 5.8](https://arxiv.org/html/2609.32784v1#S5.Thmtheorem8) ·
[Survey Question 42](https://arxiv.org/html/2610.22248v1#Thmquestion42)

## Motivation

CFV's Theorems 2.1 and 3.5 give existence and the dimension bound. In
dimension two, injectivity gives a lower bound of two and one pair
coordinate gives an upper bound of three. CFV's Definition 3.1 requires the
target product span to lie in the specified image, and Proposition 3.2 shows
that requiring an envelope preserves the minimum dimension among evolution
embeddings. [Definition 3.1](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem1) ·
[Proposition 3.2](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem2) ·
[Theorem 2.1](https://arxiv.org/html/2609.32784v1#S2.Thmtheorem1) ·
[Theorem 3.5](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5)

## Gap

The dimension bound leaves open the possible multiplication tables at the
minimum dimension. CFV's Remark 5.7 gives two nonisomorphic
three-dimensional minimal envelopes for the complex dual numbers.
Over $\mathbb F_2$ the dual of a two-dimensional source has only three
nonzero forms, which constrains the coordinate restrictions of a minimum
envelope. [Remark 5.7](https://arxiv.org/html/2609.32784v1#S5.Thmtheorem7)

## Route

In a source basis $e_0,e_1$, send $(x_0,x_1)$ to
$(x_0,x_1,x_0+x_1)$. Give the three target basis vectors squares
$f(\mu(e_0,e_0)-\mu(e_0,e_1))$, $f(\mu(e_1,e_1)-\mu(e_0,e_1))$ and
$f(\mu(e_0,e_1))$. Set mixed target products to zero. The first two
coordinates recover the input, the three weights lie in its image, and
multiplicativity follows from checking the four ordered source basis pairs.
Choose the least dimension with a coordinate envelope. Transport any finite
competitor to a coordinate space to compare its dimension.

If the minimum dimension is two, both embeddings are isomorphisms. If it
is three, the source has no natural basis, since such a basis would make the
source its own envelope. Injectivity forces the restrictions of the three
target coordinates to detect every nonzero source vector. If these
restrictions use only two distinct nonzero forms, their dual vectors
form a source natural basis. Otherwise the restrictions can be ordered as
$x_0,x_1,x_0+x_1$. Matching this order intertwines the embeddings. The mixed
source product determines the third weight and each source square then
determines one of the first two weights, so the matching preserves products.

## Falsifier

A two-dimensional commutative bilinear $\mathbb F_2$-algebra without any
finite envelope, or a pair of minimum envelopes without a multiplicative
linear equivalence intertwining their embeddings, would contradict the
stated result. A three-dimensional envelope with repeated or zero
restrictions provides a test for the source natural basis argument.

## Evidence

`D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.result` states both
existence and uniqueness on the actual targets. It uses the existing
`IsEvolutionAlgebra` and `Annihilator.square`. The comparison with arbitrary
finite-dimensional carriers is equivalent to comparison with coordinate
carriers. The finite calculation concerns the three restricted coordinate
forms, and the proofs of multiplicativity and uniqueness use bilinearity on
the full vector spaces.

## Triage

The two-dimensional case over $\mathbb F_2$ of Question 5.8 and the
uniqueness clause of survey Question 42 is proved by
`D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.result`.
Uniqueness holds over the specified source embeddings.

### What the settlement shows

The same rank bound gives two different mechanisms. In rank two the
embeddings already give the isomorphism. In rank three the three nonzero
forms on the binary source and their forced diagonal weights determine it.
The complex example shows that the statement for all fields in dimension
two fails. The remaining field and dimension classification is open.

## ASSUMED-UNVERIFIED

Publication priority is unverified. The inspected CFV article and survey,
Dylan Z. Liu's *Commutative Algebras of Maximal Evolution Dimension* and
public repository searches yielded no exact two-dimensional $\mathbb F_2$
uniqueness result. Liu's Theorem 1.3(a) characterizes when the minimum
dimension in dimension two is three by absence of independent vectors with
zero mixed product. The other clauses of survey Question 42 have separate
scopes. [Liu, Theorem 1.3(a)](https://doi.org/10.5281/zenodo.23608107)
